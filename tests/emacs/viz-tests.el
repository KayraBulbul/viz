;;; viz-tests.el --- Tests of the Emacs front end of viz  -*- lexical-binding: t; -*-

;;; Commentary:

;; Run from the repository root:
;;   emacs --batch -Q -L emacs -l tests/emacs/viz-tests.el -f ert-run-tests-batch-and-exit
;; The tests that run the real binary are skipped until `cargo build' made one.

;;; Code:

(require 'ert)
(require 'ert-x)
(require 'viz-cli)

(defconst viz-tests--repo
  (file-truename
   (expand-file-name "../.." (file-name-directory (or load-file-name buffer-file-name))))
  "The checkout that these tests are in.")

(defconst viz-tests--built
  (cl-find-if #'file-executable-p
              (list (expand-file-name "target/release/viz" viz-tests--repo)
                    (expand-file-name "target/debug/viz" viz-tests--repo)))
  "The viz binary that cargo built in this checkout, if any.")

(defmacro viz-tests--with-dir (dir &rest body)
  "Run BODY with DIR bound to a new directory, and delete it afterwards."
  (declare (indent 1))
  `(let ((,dir (file-truename (make-temp-file "viz-tests" t))))
     (unwind-protect (progn ,@body)
       (delete-directory ,dir t))))

(defun viz-tests--write (file &rest text)
  "Write TEXT to FILE as it is, and make the directories above it."
  (make-directory (file-name-directory file) t)
  (let ((coding-system-for-write 'no-conversion))
    (write-region (apply #'concat text) nil file nil 'silent))
  file)

(defun viz-tests--script (dir &rest lines)
  "Return a new executable shell script of LINES in DIR."
  (let ((file (make-temp-file (expand-file-name "fakeviz" dir))))
    (viz-tests--write file "#!/bin/sh\n" (string-join lines "\n") "\n")
    (set-file-modes file #o755)
    file))

(defun viz-tests--wait (done &optional seconds)
  "Handle processes and timers until DONE returns non-nil, at most SECONDS."
  (with-timeout ((or seconds 15) nil)
    (while (not (funcall done))
      (accept-process-output nil 0.01))
    t))

(defun viz-tests--scan (root)
  "Scan ROOT and wait for what the callback gets: (ERROR INDEX)."
  (let (result)
    (viz-cli-scan root (lambda (&rest args) (setq result args)))
    (should (viz-tests--wait (lambda () result)))
    result))

(defun viz-tests--index (&rest graph)
  "Index GRAPH, the keys of a `viz scan' result, as a scan of /proj does."
  (dolist (default '((:version . 1) (:root . "/proj") (:nodes . []) (:edges . [])))
    (unless (plist-member graph (car default))
      (setq graph (plist-put graph (car default) (cdr default)))))
  (viz-tests--with-dir dir
    (let* ((json (viz-tests--write (expand-file-name "graph.json" dir)
                                   (json-serialize graph)))
           (viz-bin (viz-tests--script dir (concat "cat " json)))
           (result (viz-tests--scan dir)))
      (should-not (car result))
      (cadr result))))

(defun viz-tests--leftovers ()
  "Return the buffers and processes that scans left behind."
  (append (seq-filter (lambda (buffer)
                        (string-prefix-p " *viz-scan" (buffer-name buffer)))
                      (buffer-list))
          (seq-filter (lambda (proc) (string-prefix-p "viz" (process-name proc)))
                      (process-list))))

(defun viz-tests--ids (nodes)
  "Return the ids of NODES."
  (mapcar #'viz-node-id nodes))

;;; Paths

(ert-deftest viz-root-follows-markers ()
  (viz-tests--with-dir tmp
    (cl-flet ((root-of (file)
                (let* ((vc-handled-backends nil)
                       (buffer (find-file-noselect (expand-file-name file tmp))))
                  (unwind-protect (viz-cli-root buffer)
                    (kill-buffer buffer)))))
      ;; Names that a shell or a glob would change.
      (dolist (name '("with space" "br[ab]x" "dol$HOME" "tick`touch PWNED`"))
        (make-directory (expand-file-name (concat name "/.git") tmp) t)
        (viz-tests--write (expand-file-name (concat name "/a.lua") tmp) "")
        (should (equal (root-of (concat name "/a.lua")) (expand-file-name name tmp))))
      ;; The repository wins over a member of its workspace.
      (make-directory (expand-file-name "ws/.git" tmp) t)
      (viz-tests--write (expand-file-name "ws/crates/sub/Cargo.toml" tmp) "")
      (viz-tests--write (expand-file-name "ws/crates/sub/src/main.rs" tmp) "")
      (let ((ws (expand-file-name "ws" tmp)))
        (should (equal (root-of "ws/crates/sub/src/main.rs") ws))
        (should (equal (root-of "ws/crates/sub/newdir/deep/new.rs") ws))
        (make-symbolic-link ws (expand-file-name "link" tmp))
        (should (equal (root-of "link/crates/sub/src/main.rs") ws))
        ;; A link to a file is in the project of that file.
        (make-directory (expand-file-name "other" tmp))
        (make-symbolic-link (expand-file-name "ws/crates/sub/src/main.rs" tmp)
                            (expand-file-name "other/link.rs" tmp))
        (should (equal (root-of "other/link.rs") ws))
        ;; A buffer without a file is searched from its directory.
        (with-temp-buffer
          (setq default-directory (expand-file-name "ws/crates/sub/src/" tmp))
          (should (equal (viz-cli-root) ws))))
      ;; Without a repository, the nearest other marker is the root.
      (viz-tests--write (expand-file-name "cs/global.json" tmp) "{}")
      (should (equal (root-of "cs/src/App/Program.cs") (expand-file-name "cs" tmp)))
      (let ((viz-root-markers '("Cargo.toml")))
        (should (equal (root-of "ws/crates/sub/src/main.rs")
                       (expand-file-name "ws/crates/sub" tmp))))
      ;; A repository of dotfiles in the home directory does not take over a project.
      (let ((process-environment (cons (concat "HOME=" tmp) process-environment)))
        (make-directory (expand-file-name ".git" tmp))
        (should (equal (root-of "cs/src/App/Program.cs") (expand-file-name "cs" tmp)))
        (should (equal (root-of "plain/notes.txt") tmp))))))

(ert-deftest viz-relative-path-stops-at-the-root ()
  (should (equal (viz-cli-relative "/a/viz" "/a/viz/src/x.rs") "src/x.rs"))
  (should-not (viz-cli-relative "/a/viz" "/a/viz2/x.rs"))
  (should-not (viz-cli-relative "/a/viz" "/a/viz"))
  (viz-tests--with-dir tmp
    (let ((file (viz-tests--write (expand-file-name "real/src/x.rs" tmp) "")))
      (make-symbolic-link (expand-file-name "real" tmp) (expand-file-name "link" tmp))
      (should (equal (viz-cli-relative (expand-file-name "link" tmp) file) "src/x.rs")))))

(ert-deftest viz-bin-configured ()
  (viz-tests--with-dir tmp
    (let ((viz-bin (viz-tests--script tmp "exit 0")))
      (should (equal (viz-cli-bin) viz-bin)))
    (let ((viz-bin (expand-file-name "missing" tmp)))
      (should-error (viz-cli-bin) :type 'user-error))))

(ert-deftest viz-bin-built-in-the-checkout ()
  "A package manager links the files and compiles them elsewhere."
  (skip-unless viz-tests--built)
  (viz-tests--with-dir tmp
    (let ((source (expand-file-name "emacs/viz-cli.el" viz-tests--repo))
          (link (expand-file-name "viz-cli.el" tmp)))
      (make-symbolic-link source link)
      (with-temp-buffer
        (call-process (expand-file-name invocation-name invocation-directory) nil t nil
                      "--batch" "-Q" "-L" tmp "--eval"
                      (format "%S" `(progn
                                      (byte-compile-file ,link)
                                      (load ,(concat link "c"))
                                      (setq exec-path nil)
                                      (princ (concat "bin=" (viz-cli-bin))))))
        (should (string-suffix-p (concat "bin=" viz-tests--built) (buffer-string)))))))

;;; Scan

(ert-deftest viz-scan-real-project ()
  (skip-unless viz-tests--built)
  (let* ((viz-bin viz-tests--built)
         (viz-cache nil)
         (result (viz-tests--scan viz-tests--repo))
         (index (cadr result)))
    (should-not (car result))
    (should (equal (viz-index-root index) (directory-file-name viz-tests--repo)))
    (should (> (length (viz-index-project-nodes index)) 50))
    (should (viz-index-entry-points index))
    (let ((main (cl-find "main" (gethash "src/main.rs" (viz-index-by-file index))
                         :key #'viz-node-name :test #'equal)))
      (should (memq main (viz-index-entry-points index)))
      (should (member "run_scan"
                      (mapcar (lambda (edge) (viz-node-name (viz-edge-callee edge)))
                              (viz-cli-edges index main 'outgoing)))))
    (maphash (lambda (_id node)
               (should (eq (null (viz-node-file node)) (viz-node-external node))))
             (viz-index-nodes index))
    (should-error (viz-cli-scan "/nonexistent/viz/path" #'ignore) :type 'user-error)))

(ert-deftest viz-scan-gives-the-root-to-the-cli-as-it-is ()
  (viz-tests--with-dir tmp
    (let* ((root (expand-file-name "sp ace $HOME `touch PWNED`" tmp))
           (args (expand-file-name "args" tmp))
           (viz-cache nil)
           (viz-bin (viz-tests--script
                     tmp (format "printf '%%s\\n' \"$@\" > %s" args)
                     "echo '{\"version\":1,\"nodes\":[],\"edges\":[]}'")))
      (make-directory root)
      (should-not (car (viz-tests--scan root)))
      (should (equal (with-temp-buffer (insert-file-contents args) (buffer-string))
                     (concat "scan\n" root "\n--no-cache\n")))
      (should (equal (directory-files root nil "PWNED") nil)))))

(ert-deftest viz-scan-reports-failures ()
  (viz-tests--with-dir tmp
    (pcase-dolist (`(,want . ,script)
                   '(("viz scan failed: no such thing" "echo 'no such thing' >&2" "exit 2")
                     ("viz scan failed: exit code 3" "exit 3")
                     ("viz scan terminated by signal 9" "kill -9 $$")
                     ("viz scan returned empty output" "exit 0")
                     ("unsupported viz graph schema version: 2"
                      "echo '{\"version\":2,\"nodes\":[],\"edges\":[]}'")
                     ("invalid viz JSON output: missing nodes or edges array"
                      "echo '{\"version\":1,\"nodes\":[]}'")
                     ("failed to read viz JSON output: "
                      "echo '{\"version\":1,\"nodes\":[{\"id\":\"a\"'")))
      (let* ((viz-bin (apply #'viz-tests--script tmp script))
             (result (viz-tests--scan tmp)))
        (should (string-prefix-p want (car result)))
        (should-not (cadr result))))
    ;; A program that ignores the request to stop is stopped all the same.
    (let ((viz-bin (viz-tests--script tmp "trap '' TERM" "exec sleep 5"))
          result)
      (let ((viz-scan-timeout 0.2))
        (viz-cli-scan tmp (lambda (&rest args) (setq result args))))
      (should (viz-tests--wait (lambda () result) 2))
      (should (equal result '("viz scan timed out after 0.2 seconds" nil))))
    ;; A program that cannot start.
    (let ((viz-bin (viz-tests--write (expand-file-name "broken" tmp)
                                     "#!/nonexistent/interpreter\n")))
      (set-file-modes viz-bin #o755)
      (should-error (viz-cli-scan tmp #'ignore)))
    (should-not (viz-tests--leftovers))))

(ert-deftest viz-scan-cancelled ()
  (viz-tests--with-dir tmp
    (let (called proc)
      ;; While the program runs.
      (let ((viz-bin (viz-tests--script tmp "exec sleep 5")))
        (setq proc (viz-cli-scan tmp (lambda (&rest _) (setq called t)))))
      (viz-cli-cancel proc)
      (viz-cli-cancel proc)
      (should-not (viz-tests--leftovers))
      ;; While Emacs waits for the last error output of a program that failed.
      (let* ((viz-bin (viz-tests--script tmp "(sleep 0.3; echo late >&2) &" "exit 1"))
             (timer (run-with-timer 0 0.001 (lambda ()
                                              (unless (process-live-p proc)
                                                (viz-cli-cancel proc))))))
        (unwind-protect
            (progn
              (setq proc (viz-cli-scan tmp (lambda (&rest _) (setq called t))))
              (should-not (viz-tests--wait (lambda () called) 0.6)))
          (cancel-timer timer)))
      (should-not (viz-tests--leftovers)))))

(ert-deftest viz-scan-reads-a-large-graph-in-slices ()
  "Timers get to run while a graph is read, and a cancelled scan stays silent."
  (viz-tests--with-dir tmp
    (let* ((nodes (cl-loop for i below 200000
                           collect (format "{\"id\":\"f%d.py::fn%d\",\"file\":\"f%d.py\",\"line\":%d}"
                                           (/ i 100) i (/ i 100) (1+ (% i 100)))))
           (json (viz-tests--write (expand-file-name "graph.json" tmp)
                                   "{\"version\":1,\"edges\":[],\"nodes\":["
                                   (string-join nodes ",") "]}"))
           (viz-bin (viz-tests--script tmp (concat "cat " json)))
           (ticks 0) proc result
           (timer (run-with-timer 0 0.001 (lambda ()
                                            (unless (or result (process-live-p proc))
                                              (cl-incf ticks))))))
      (unwind-protect
          (progn
            (setq proc (viz-cli-scan tmp (lambda (&rest args) (setq result args))))
            (should (viz-tests--wait (lambda () result)))
            (should (= (length (viz-index-project-nodes (cadr result))) 200000))
            (should (>= ticks 2))
            ;; Cancel from a timer that runs between two slices.
            (setq result nil ticks 0)
            (setq proc (viz-cli-scan tmp (lambda (&rest args) (setq result args))))
            (should (viz-tests--wait (lambda () (> ticks 0))))
            (viz-cli-cancel proc)
            (should-not (viz-tests--wait (lambda () result) 0.5))
            (should-not (viz-tests--leftovers)))
        (cancel-timer timer)))))

;;; Index

(ert-deftest viz-index-links-and-sorts-edges ()
  (let* ((index (viz-tests--index
                 :nodes [(:id "a" :name "a" :file "x.py" :line 1 :end_line 9 :col 1)
                         (:id "b" :name "bé ×" :qualified_name "M.bé ×" :file "x.py"
                              :line 20 :col 1)
                         (:id "c" :name "c" :file "w.py" :line 5 :col 1)
                         (:id "ext" :name "print" :kind "external" :file :null
                              :external t)]
                 :edges [(:caller_id "a" :callee_id "ext" :file "x.py" :line 8 :col 3
                                     :confidence "external")
                         (:caller_id "a" :callee_id "b" :file "x.py" :line 8 :col 1
                                     :confidence "exact")
                         (:caller_id "a" :callee_id "c" :file "x.py" :line 2 :col 9)
                         (:caller_id "c" :callee_id "b" :file "w.py" :line 6 :col 1)
                         (:caller_id "a" :callee_id "gone" :file "x.py" :line 1 :col 1)]
                 :entry_points ["a" "gone" "a"]))
         (node (lambda (id) (gethash id (viz-index-nodes index)))))
    (should (equal (viz-index-root index) "/proj"))
    (should (equal (viz-node-qname (funcall node "b")) "M.bé ×"))
    (should (equal (viz-node-end-line (funcall node "b")) 20))
    (should-not (viz-node-file (funcall node "ext")))
    ;; Project nodes come by file, then by position; external ones are left out.
    (should (equal (viz-tests--ids (viz-index-project-nodes index)) '("c" "a" "b")))
    (should (equal (viz-tests--ids (viz-index-entry-points index)) '("a")))
    ;; Calls come in the order of their call sites, callers by file first.
    (should (equal (mapcar (lambda (edge)
                             (list (viz-node-id (viz-edge-callee edge))
                                   (viz-edge-confidence edge)))
                           (viz-cli-edges index (funcall node "a") 'outgoing))
                   '(("c" heuristic) ("b" exact) ("ext" external))))
    (should (equal (mapcar (lambda (edge) (viz-node-id (viz-edge-caller edge)))
                           (viz-cli-edges index (funcall node "b") 'incoming))
                   '("c" "a")))
    (should-not (viz-cli-edges index (funcall node "ext") 'outgoing))))

(ert-deftest viz-node-at-picks-the-innermost-definition ()
  (let ((index (viz-tests--index
                :nodes [(:id "module" :name "<module>" :file "a.ts" :line 1 :end_line 20 :col 1)
                        (:id "outer" :name "outer" :file "a.ts" :line 2 :end_line 10 :col 1)
                        (:id "inner" :name "inner" :file "a.ts" :line 4 :end_line 6 :col 9)
                        (:id "one" :name "one" :file "a.ts" :line 12 :end_line 12 :col 1)
                        (:id "two" :name "two" :file "a.ts" :line 12 :end_line 12 :col 25)])))
    (pcase-dolist (`(,line ,col ,want)
                   '((4 1 "inner")      ; on the line of a nested definition, before its name
                     (5 1 "inner")
                     (8 1 "outer")
                     (12 10 "one")      ; two functions on one line
                     (12 30 "two")
                     (12 nil "two")
                     (18 1 "module")))  ; top-level code
      (should (equal (viz-node-id (viz-cli-node-at index "/proj/a.ts" line col)) want)))
    (should (equal (viz-node-id (viz-cli-node-at index "a.ts" 5 1)) "inner"))
    (should-not (viz-cli-node-at index "/proj/a.ts" 25 1))
    (should-not (viz-cli-node-at index "/proj/other.ts" 5 1))))

(provide 'viz-tests)
;;; viz-tests.el ends here
