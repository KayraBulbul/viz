;;; viz-tests.el --- Tests of the Emacs front end of viz  -*- lexical-binding: t; -*-

;;; Commentary:

;; Run from the repository root:
;;   emacs --batch -Q -L emacs -l tests/emacs/viz-tests.el -f ert-run-tests-batch-and-exit
;; The tests that run the real binary are skipped until `cargo build' made one.

;;; Code:

(require 'ert)
(require 'ert-x)
(require 'viz-cli)
(require 'viz-tree)
(require 'viz)
(require 'viz-eglot)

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

;;; Tree

(defun viz-tests--lines (tree)
  "Return the text of the rows of TREE."
  (mapcar (lambda (row) (substring-no-properties (viz-tree-row-text row)))
          (viz-tree-rows tree)))

(defun viz-tests--calls ()
  "Index a small project: main and lonely call Éclair, which calls back."
  (viz-tests--index
   :nodes [(:id "main" :name "main" :file "a.py" :line 1 :end_line 5 :col 1)
           (:id "eclair" :name "Éclair" :qualified_name "Pastry.Éclair" :file "a.py"
                :line 6 :end_line 9 :col 1)
           (:id "lonely" :name "lonely" :file "b.py" :line 10 :end_line 12 :col 1)
           (:id "logger" :name "logger" :file "b.py" :line 20 :end_line 22 :col 1)
           (:id "print" :name "print" :kind "external" :file :null :external t)
           (:id "println" :name "println" :kind "external" :file :null :external t)]
   :edges [(:caller_id "main" :callee_id "eclair" :file "a.py" :line 2 :col 5
                       :confidence "heuristic")
           (:caller_id "main" :callee_id "eclair" :file "a.py" :line 3 :col 5
                       :confidence "exact")
           (:caller_id "main" :callee_id "print" :file "a.py" :line 4 :col 5
                       :confidence "external")
           (:caller_id "main" :callee_id "logger" :file "a.py" :line 5 :col 5
                       :confidence "exact")
           (:caller_id "eclair" :callee_id "main" :file "a.py" :line 7 :col 5
                       :confidence "exact")
           (:caller_id "eclair" :callee_id "lonely" :file "a.py" :line 8 :col 5
                       :confidence "heuristic")
           (:caller_id "lonely" :callee_id "eclair" :file "b.py" :line 11 :col 5
                       :confidence "exact")
           (:caller_id "logger" :callee_id "println" :file "b.py" :line 21 :col 5
                       :confidence "external")]
   :entry_points ["main"]))

(ert-deftest viz-tree-shows-each-call-once ()
  (let* ((tree (viz-tree-create (viz-tests--calls)))
         (row (lambda (n) (nth n (viz-tree-rows tree)))))
    ;; The only root starts expanded.  Two calls of Éclair show as one row
    ;; with the certain call, and the external print stays hidden.
    (should (equal (viz-tests--lines tree)
                   '("▾ main  a.py:1"
                     "  ▸ Pastry.Éclair ×2  a.py:6"
                     "  • logger  b.py:20")))
    (let* ((eclair (funcall row 1))
           (text (viz-tree-row-text eclair)))
      (should (equal (mapcar (lambda (part)
                               (get-text-property (string-search part text) 'face text))
                             '("▸" "Pastry" "×2" "a.py"))
                     '(viz-glyph viz-node-name viz-count viz-location)))
      (should (viz-tree-set-expanded tree eclair t))
      (should-not (viz-tree-set-expanded tree eclair t)))
    (should (equal (viz-tests--lines tree)
                   '("▾ main  a.py:1"
                     "  ▾ Pastry.Éclair ×2  a.py:6"
                     "    ↺ main [cycle]  a.py:1"
                     "    ▸ lonely ~  b.py:10"
                     "  • logger  b.py:20")))
    ;; A row that repeats an ancestor cannot be expanded.
    (should-not (viz-tree-set-expanded tree (funcall row 2) t))
    (setf (viz-tree-show-external tree) t)
    (should (viz-tree-set-expanded tree (funcall row 5) t))
    (should (equal (viz-tests--lines tree)
                   '("▾ main  a.py:1"
                     "  ▾ Pastry.Éclair ×2  a.py:6"
                     "    ↺ main [cycle]  a.py:1"
                     "    ▸ lonely ~  b.py:10"
                     "  • print [ext]"
                     "  ▾ logger  b.py:20"
                     "    • println [ext]")))
    ;; Asked about one row, the tree gives that row and the rows below it.
    (should (equal (mapcar (lambda (row) (viz-node-id (viz-row-node row)))
                           (viz-tree-rows tree (funcall row 1)))
                   '("eclair" "main" "lonely")))
    (let ((eclair (funcall row 1)))
      (should (viz-tree-set-expanded tree eclair nil))
      (should-not (viz-tree-set-expanded tree eclair nil)))
    ;; A row whose calls got hidden forgets that it was expanded.
    (setf (viz-tree-show-external tree) nil)
    (should-not (viz-tree-set-expanded tree (funcall row 2) nil))
    (setf (viz-tree-show-external tree) t)
    (should (equal (viz-tests--lines tree)
                   '("▾ main  a.py:1"
                     "  ▸ Pastry.Éclair ×2  a.py:6"
                     "  • print [ext]"
                     "  ▸ logger  b.py:20")))))

(ert-deftest viz-tree-shows-callers ()
  (let* ((index (viz-tests--calls))
         (node (lambda (id) (gethash id (viz-index-nodes index))))
         (tree (viz-tree-create index :roots (list (funcall node "eclair")))))
    (should (viz-tree-set-expanded tree (nth 1 (viz-tree-rows tree)) t))
    (should (equal (length (viz-tree-rows tree)) 5))
    (should (viz-tree-set-mode tree 'incoming))
    (should-not (viz-tree-set-mode tree 'incoming))
    (should (equal (viz-tests--lines tree)
                   '("▾ Pastry.Éclair  a.py:6"
                     "  ▸ main ×2  a.py:1"
                     "  ▸ lonely  b.py:10")))
    ;; A change of direction collapses every row but the only root.
    (should (viz-tree-set-mode tree 'outgoing))
    (should (equal (viz-tests--lines tree)
                   '("▾ Pastry.Éclair  a.py:6"
                     "  ▸ main  a.py:1"
                     "  ▸ lonely ~  b.py:10")))
    (let ((alone (viz-tests--index
                  :nodes [(:id "a" :name "a" :file "a.py" :line 1)
                          (:id "b" :name "b" :file "a.py" :line 3)]
                  :edges [(:caller_id "a" :callee_id "b" :file "a.py" :line 2 :col 1)])))
      ;; A function that nothing calls shows no callers, and not its own calls.
      (should (equal (viz-tests--lines
                      (viz-tree-create alone :mode 'incoming
                                       :roots (list (gethash "a" (viz-index-nodes alone)))))
                     '("• a  a.py:1")))
      ;; Without entry points, every function of the project is a root.
      (should (equal (viz-tests--lines (viz-tree-create alone))
                     '("▸ a  a.py:1" "• b  a.py:3"))))))

(ert-deftest viz-tree-filters-by-name-and-file ()
  (let* ((index (viz-tests--calls))
         (tree (viz-tree-create index))
         (found (lambda (filter)
                  (viz-tree-set-filter tree filter)
                  (viz-tests--ids (viz-tree-root-nodes tree)))))
    (should (equal (funcall found "éCLAIR") '("eclair")))
    (should (equal (funcall found "pastry.") '("eclair")))
    ;; By file: the entry point first, then the rest in order of position.
    (should (equal (funcall found "A.PY") '("main" "eclair")))
    (should (equal (funcall found ".py") '("main" "eclair" "lonely" "logger")))
    (should (equal (funcall found "print") nil))
    ;; External functions come last, by name.
    (setf (viz-tree-show-external tree) t)
    (should (equal (funcall found "p")
                   '("main" "eclair" "lonely" "logger" "print" "println")))
    (should (viz-tree-set-filter tree ""))
    (should-not (viz-tree-set-filter tree ""))
    (should (equal (viz-tests--ids (viz-tree-root-nodes tree)) '("main"))))
  ;; A tree that was opened at a function only finds what that function reaches.
  (let* ((chain (cl-loop for i below 3000
                         collect `(:id ,(format "f%d" i) :file "c.py" :line ,(1+ i))))
         (index (viz-tests--index
                 :nodes (vconcat chain [(:id "apart" :name "f2999x" :file "d.py" :line 1)])
                 :edges (vconcat
                         (cl-loop for i below 2999
                                  collect `(:caller_id ,(format "f%d" i)
                                            :callee_id ,(format "f%d" (1+ i))
                                            :file "c.py" :line ,(1+ i) :col 1)))))
         (tree (viz-tree-create index :filter "f2999"
                                :roots (list (gethash "f0" (viz-index-nodes index))))))
    (should (equal (viz-tests--ids (viz-tree-root-nodes tree)) '("f2999")))
    (viz-tree-set-mode tree 'incoming)
    (should (equal (viz-tree-root-nodes tree) nil))))

;;; Tree buffer

(defun viz-tests--graph (dir &optional shift without)
  "Write the graph that the fake viz binary of the project DIR prints.
In it `entry' calls `leaf' twice and the external `print', and `leaf'
calls `helper' of another file.  SHIFT moves the functions of app.py
that many lines down, which changes their ids as it does in a real
scan.  WITHOUT is the name of a function to leave out."
  (let* ((shift (or shift 0))
         (id (lambda (name line) (format "app.py::%s:%d" name (+ line shift))))
         (entry (funcall id "entry" 4))
         (leaf (funcall id "leaf" 1))
         (gone (pcase without ("entry" entry) ("leaf" leaf) (_ without)))
         (keep (lambda (items)
                 (vconcat (seq-remove (lambda (item)
                                        (and gone
                                             (member gone
                                                     (list (plist-get item :id)
                                                           (plist-get item :caller_id)
                                                           (plist-get item :callee_id)))))
                                      items)))))
    (viz-tests--write
     (expand-file-name "graph.json" dir)
     (json-serialize
      `(:version 1 :root ,dir
        :nodes ,(funcall
                 keep
                 `((:id ,entry :name "entry" :file "app.py" :line ,(+ 4 shift)
                        :end_line ,(+ 6 shift) :col 5)
                   (:id ,leaf :name "leaf" :file "app.py" :line ,(+ 1 shift)
                        :end_line ,(+ 2 shift) :col 5)
                   (:id "helper" :name "helper" :file "lib/util.zz" :line 3
                        :end_line 3 :col 13)
                   (:id "print" :name "print" :kind "external" :file :null
                        :external t)))
        :edges ,(funcall
                 keep
                 `((:caller_id ,entry :callee_id "print" :file "app.py"
                               :line ,(+ 5 shift) :col 5 :confidence "external")
                   (:caller_id ,entry :callee_id ,leaf :file "app.py"
                               :line ,(+ 5 shift) :col 11 :confidence "exact")
                   (:caller_id ,entry :callee_id ,leaf :file "app.py"
                               :line ,(+ 6 shift) :col 12 :confidence "exact")
                   (:caller_id ,leaf :callee_id "helper" :file "app.py"
                               :line ,(+ 2 shift) :col 12 :confidence "heuristic")))
        :entry_points [,entry])))))

(defmacro viz-tests--with-project (dir &rest body)
  "Run BODY with DIR bound to a small project that a fake viz binary scans.
`viz-tests--graph' describes its graph."
  (declare (indent 1))
  `(viz-tests--with-dir ,dir
     (viz-tests--write (expand-file-name "app.py" ,dir)
                       "def leaf():\n    return helper()\n\n"
                       "def entry():\n    print(leaf())\n    return leaf()\n\n"
                       "entry()\n")
     (viz-tests--write (expand-file-name "lib/util.zz" ,dir)
                       "# utils\nx = 1\nééé = 2; helper = lambda: 0\n")
     (let ((viz-bin (viz-tests--script ,dir (concat "cat " (viz-tests--graph ,dir)))))
       (unwind-protect (progn ,@body)
         (viz-quit)
         (delete-other-windows)
         (dolist (buffer (buffer-list))
           (when (buffer-file-name buffer)
             (kill-buffer buffer)))))))

(defun viz-tests--open (command &rest args)
  "Call COMMAND with ARGS and wait for the tree that it opens."
  (viz-quit)
  (apply command args)
  (should (viz-tests--wait (lambda () (get-buffer "*viz*")))))

(defun viz-tests--keys (keys)
  "Type KEYS as a user does."
  (execute-kbd-macro (kbd keys)))

(defun viz-tests--tree ()
  "Return the header line and the lines of the tree buffer."
  (with-current-buffer "*viz*"
    (cons header-line-format
          (split-string (buffer-substring-no-properties (point-min) (point-max))
                        "\n"))))

(defun viz-tests--preview ()
  "Return the header line of the preview and the line that it points at."
  (let ((window (get-buffer-window "*viz-preview*")))
    (with-current-buffer "*viz-preview*"
      (save-excursion
        (goto-char (window-point window))
        (list header-line-format
              (buffer-substring-no-properties (pos-bol) (pos-eol))
              (and (overlays-at (point)) t))))))

(ert-deftest viz-tree-buffer-keys ()
  (viz-tests--with-project dir
    (viz-tests--open #'viz dir)
    ;; The tree is on the left, the source of its first row on the right.
    (should (equal (mapcar (lambda (window) (buffer-name (window-buffer window)))
                           (window-list nil nil (frame-first-window)))
                   '("*viz*" "*viz-preview*")))
    (should (eq (window-buffer) (get-buffer "*viz*")))
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] (2)" "▾ entry  app.py:4" "  ▸ leaf ×2  app.py:1")))
    (should (equal (viz-tests--preview) '(" app.py:4" "def entry():" t)))
    ;; Expand, and the preview follows point into another file.
    (viz-tests--keys "j l j")
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] (3)" "▾ entry  app.py:4" "  ▾ leaf ×2  app.py:1"
                     "    • helper ~  lib/util.zz:3")))
    (should (equal (viz-tests--preview)
                   '(" lib/util.zz:3" "ééé = 2; helper = lambda: 0" t)))
    ;; Each file gets its own major mode, or none.
    (should (eq (buffer-local-value 'major-mode (get-buffer "*viz-preview*"))
                'fundamental-mode))
    ;; On a row that is not expanded, h goes to the row above it in the tree.
    (viz-tests--keys "h")
    (should (equal (viz-tests--preview) '(" app.py:1" "def leaf():" t)))
    (should-not (eq (buffer-local-value 'major-mode (get-buffer "*viz-preview*"))
                    'fundamental-mode))
    (viz-tests--keys "h")
    (should (equal (length (viz-tests--tree)) 3))
    (viz-tests--keys "TAB z c z o k z c")
    (should (equal (viz-tests--tree) '(" viz [Outgoing] (1)" "▸ entry  app.py:4")))
    ;; External calls show the place of the call.
    ;; A row that is shown again is expanded as it was.
    (viz-tests--keys "l e j")
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] [ext] (4)" "▾ entry  app.py:4" "  • print [ext]"
                     "  ▾ leaf ×2  app.py:1" "    • helper ~  lib/util.zz:3")))
    (should (equal (viz-tests--preview)
                   '(" app.py:5 (call site -> print)" "    print(leaf())" t)))
    ;; Callers.
    (viz-tests--keys "i")
    (should (equal (viz-tests--tree) '(" viz [Incoming] [ext] (1)" "• entry  app.py:4")))
    (viz-tests--keys "o e")
    ;; The filter.
    (viz-tests--keys "/ H E L P RET")
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] [/HELP] (1)" "• helper  lib/util.zz:3")))
    (viz-tests--keys "/ C-a C-k 1 0 0 % RET")
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] [/100%%] (0)"
                     "  (no matches for '100%', press C-l to clear)")))
    (should (equal (viz-tests--preview) '(" Preview" "No symbols match filter: 100%" nil)))
    (viz-tests--keys "/ C-a C-k n o p e RET")
    (should (equal (viz-tests--preview) '(" Preview" "No symbols match filter: nope" nil)))
    ;; An external function that the filter found has no call to show.
    (viz-tests--keys "/ C-a C-k p r i n t RET")
    (should (equal (viz-tests--preview) '(" Preview" "No symbols match filter: print" nil)))
    (viz-tests--keys "e RET")
    (should (equal (viz-tests--tree) '(" viz [Outgoing] [ext] [/print] (1)" "• print [ext]")))
    (should (equal (viz-tests--preview) '(" External" "External symbol: print" nil)))
    (viz-tests--keys "e")
    (should (equal (viz-tests--preview) '(" Preview" "No symbols match filter: print" nil)))
    (viz-tests--keys "C-l")
    (should (equal (car (viz-tests--tree)) " viz [Outgoing] (2)"))
    ;; A file that is gone.
    (delete-file (expand-file-name "lib/util.zz" dir))
    (viz-tests--keys "j l j")
    (should (equal (viz-tests--preview)
                   (list " lib/util.zz"
                         (concat "File not found: " (expand-file-name "lib/util.zz" dir))
                         nil)))
    (viz-tests--keys "RET")
    (should (get-buffer "*viz*"))
    ;; A link to a file that is too large to show.
    (viz-tests--write (expand-file-name "big" dir) (make-string (* 3 1024 1024) ?x))
    (make-symbolic-link (expand-file-name "big" dir) (expand-file-name "lib/util.zz" dir))
    (viz-tests--keys "k j")
    (should (equal (viz-tests--preview)
                   '(" lib/util.zz" "File too large to preview (3145728 bytes)" nil)))
    ;; q also closes the tree from the preview window.
    (viz-tests--keys "C-x o q")
    (should-not (get-buffer "*viz*"))))

(ert-deftest viz-jump-and-quit-put-the-windows-back ()
  (viz-tests--with-project dir
    (let ((app (find-file (expand-file-name "app.py" dir)))
          (other (get-buffer-create "*viz-tests-other*")))
      (set-window-buffer (split-window) other)
      (goto-char (point-min))
      (forward-line 4)
      (viz-tests--open #'viz dir)
      (should (equal (length (window-list)) 2))
      (viz-tests--keys "q")
      (should-not (get-buffer "*viz*"))
      (should-not (get-buffer "*viz-preview*"))
      (should (equal (mapcar #'window-buffer (window-list)) (list app other)))
      (should (equal (line-number-at-pos) 5))
      ;; A second tree replaces the first, and the windows of before both
      ;; come back, also when only the preview is left on the frame.
      (viz-tests--open #'viz dir)
      (let ((first (get-buffer "*viz*")))
        (viz dir)
        (should (viz-tests--wait (lambda () (not (eq first (get-buffer "*viz*")))))))
      (viz-tests--keys "C-x o C-x 1 q")
      (should (equal (mapcar #'window-buffer (window-list)) (list app other)))
      ;; Enter goes to the definition, at its byte column.
      (viz-tests--open #'viz dir)
      (viz-tests--keys "j l j RET")
      (should (equal (mapcar (lambda (window) (buffer-name (window-buffer window)))
                             (window-list))
                     '("util.zz" "*viz-tests-other*")))
      (should (equal (list (line-number-at-pos) (current-column)) '(3 9)))
      (should-not (get-buffer "*viz*"))
      ;; And the place it came from is one step back.
      (xref-go-back)
      (should (equal (list (current-buffer) (line-number-at-pos)) (list app 5)))
      ;; For an external function, Enter goes to the call of it.
      (viz-tests--open #'viz dir)
      (viz-tests--keys "e j RET")
      (should (equal (list (current-buffer) (line-number-at-pos) (current-column))
                     (list app 5 4)))
      (kill-buffer other))))

(ert-deftest viz-cursor-starts-at-the-function-at-point ()
  (viz-tests--with-project dir
    (find-file (expand-file-name "app.py" dir))
    (goto-char (point-min))
    (forward-line 1)
    (viz-tests--open #'viz-cursor)
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] (2)" "▾ leaf  app.py:1"
                     "  • helper ~  lib/util.zz:3")))
    ;; Outside of every function, the tree starts at the entry points.
    (viz-tests--keys "q")
    (goto-char (point-max))
    (ert-with-message-capture messages
      (viz-tests--open #'viz-cursor)
      (should (string-search "viz: no function at point; showing the entry points"
                             messages)))
    (should (equal (cadr (viz-tests--tree)) "▾ entry  app.py:4"))))

(ert-deftest viz-opens-from-a-dedicated-side-window ()
  (viz-tests--with-project dir
    (let* ((side (get-buffer-create "*viz-tests-side*"))
           (window (display-buffer-in-side-window
                    side '((side . left) (window-width . 45)))))
      (with-current-buffer side
        (setq-local window-size-fixed 'width))
      (set-window-dedicated-p window t)
      (select-window window)
      (viz-tests--open #'viz dir)
      (should (equal (mapcar (lambda (window) (buffer-name (window-buffer window)))
                             (window-list nil nil (frame-first-window)))
                     '("*viz*" "*viz-preview*")))
      (viz-tests--keys "q")
      (should (eq (window-buffer) side))
      (should (window-dedicated-p))
      (should (equal (length (window-list)) 2))
      (kill-buffer side))))

(ert-deftest viz-waits-for-the-minibuffer-and-for-the-last-command ()
  (viz-tests--with-project dir
    (find-file (expand-file-name "app.py" dir))
    ;; A scan that ends while the user types in the minibuffer shows its
    ;; tree afterwards.
    (viz dir)
    (let (shown)
      (minibuffer-with-setup-hook
          (lambda ()
            (setq shown (viz-tests--wait (lambda () (get-buffer "*viz*")) 0.4)))
        (let ((executing-kbd-macro [return]))
          (read-string "A question: ")))
      (should-not shown))
    (should (viz-tests--wait (lambda () (get-buffer "*viz*"))))
    (viz-tests--keys "q")
    ;; Of two commands in a row, the second one wins.
    (viz dir)
    (viz-tests--open #'viz-cursor)
    (should (equal (cadr (viz-tests--tree)) "▾ leaf  app.py:1"))
    (should-not (viz-tests--leftovers))))

(ert-deftest viz-keys-in-evil-normal-state ()
  (skip-unless (require 'evil nil t))
  (viz-tests--with-project dir
    (unwind-protect
        (progn
          (evil-mode 1)
          (viz-tests--open #'viz dir)
          (should (eq (buffer-local-value 'evil-state (get-buffer "*viz*")) 'normal))
          (viz-tests--keys "j l j")
          (should (equal (cadr (viz-tests--preview)) "ééé = 2; helper = lambda: 0"))
          (viz-tests--keys "h h e")
          (should (equal (viz-tests--tree)
                         '(" viz [Outgoing] [ext] (3)" "▾ entry  app.py:4"
                           "  • print [ext]" "  ▸ leaf ×2  app.py:1")))
          (viz-tests--keys "i o / l e a f RET")
          (should (equal (car (viz-tests--tree)) " viz [Outgoing] [ext] [/leaf] (1)"))
          (viz-tests--keys "C-l g g z c")
          (should (equal (viz-tests--tree)
                         '(" viz [Outgoing] [ext] (1)" "▸ entry  app.py:4")))
          (viz-tests--keys "q")
          (should-not (get-buffer "*viz*"))
          (viz-tests--open #'viz dir)
          (viz-tests--keys "<escape>")
          (should-not (get-buffer "*viz*"))
          ;; And from the preview window.
          (viz-tests--open #'viz dir)
          (viz-tests--keys "C-w l q")
          (should-not (get-buffer "*viz*"))
          (viz-tests--open #'viz dir)
          (viz-tests--keys "j C-w l <escape>")
          (should-not (get-buffer "*viz*")))
      (evil-mode -1))))

;;; Unsaved edits

(ert-deftest viz-line-map-translates-through-unsaved-edits ()
  (viz-tests--with-dir dir
    (let ((file (expand-file-name "f.txt" dir)))
      (pcase-dolist
          (`(,saved ,unsaved ,to-file ,to-buffer)
           ;; The saved text, the unsaved one, and what each line of the
           ;; unsaved text and each line of the file translate to.
           '(("a\nb\nc\n" "a\nB\nc\n"   ; changed in place
              ((1 . t) (2 . t) (3 . t)) ((1 . t) (2 . t) (3 . t)))
             ("a\nb\nc\n" "X\nY\na\nb\nc\n" ; lines added at the top
              ((1) (1) (1 . t) (2 . t) (3 . t)) ((3 . t) (4 . t) (5 . t)))
             ("a\nb\nc\nd\n" "a\nd\n"     ; lines removed
              ((1 . t) (4 . t)) ((1 . t) (1) (1) (2 . t)))
             ("x\n}\ny\n" "x\n}\n}\ny\n"  ; a line added next to its twin
              ((1 . t) (2 . t) (2) (3 . t)) ((1 . t) (2 . t) (4 . t)))
             ("alpha\nbeta\nALPHA\n" "ALPHA\n" ; lines that differ in case only
              ((3 . t)) ((1) (1) (1 . t)))
             ("é\nb\n" "x\né\nb\n"
              ((1) (1 . t) (2 . t)) ((2 . t) (3 . t)))
             ;; A line after the last one, where point is after a last newline.
             ("a\nb\n" "a\nb\n" ((1 . t) (2 . t) (3 . t)) ((1 . t) (2 . t) (3 . t)))
             ("a\nb\n" "a\nB\n" ((1 . t) (2 . t) (3 . t)) ((1 . t) (2 . t) (3 . t)))
             ("a\nb\n" "X\na\nb\n" ((1) (1 . t) (2 . t) (3 . t)) ((2 . t) (3 . t) (4 . t)))
             ;; The last line with and without its newline.
             ("a\nb" "a\nb\n" ((1 . t) (2 . t) (3 . t)) ((1 . t) (2 . t) (3 . t)))
             ("a\nb\n" "a\nb" ((1 . t) (2 . t)) ((1 . t) (2 . t)))
             ("a\nb\n" "a\nb\nc" ((1 . t) (2 . t) (2)) ((1 . t) (2 . t)))
             ("a\nb\nc" "a\nb\n" ((1 . t) (2 . t)) ((1 . t) (2 . t) (2)))
             ("a\nb\n" "X\na\nb" ((1) (1 . t) (2 . t)) ((2 . t) (3 . t)))
             ("a\nb\nc\nd\n" "" ((1)) ((1) (1) (1) (1)))))
        (viz-tests--write file saved)
        (with-current-buffer (find-file-noselect file)
          (unwind-protect
              (progn
                (erase-buffer)
                (insert unsaved)
                (let ((map (viz-cli-line-map (current-buffer))))
                  (should (equal (list saved unsaved
                                       (mapcar map (number-sequence 1 (length to-file)))
                                       (mapcar (lambda (line) (funcall map line t))
                                               (number-sequence 1 (length to-buffer))))
                                 (list saved unsaved to-file to-buffer)))))
            (set-buffer-modified-p nil)
            (kill-buffer)))))))

(ert-deftest viz-follows-unsaved-edits ()
  "The scan reads the saved file; point, the preview and a jump use the buffer."
  (viz-tests--with-project dir
    (let ((root-at
           (lambda (line &optional narrow)
             "The first row of `viz-cursor' on LINE, and what it warns about.
With NARROW, the buffer shows nothing but that line."
             (widen)
             (goto-char (point-min))
             (forward-line (1- line))
             (when narrow
               (narrow-to-region (pos-bol) (pos-eol)))
             (ert-with-message-capture messages
               (viz-tests--open #'viz-cursor)
               (prog1 (list (cadr (viz-tests--tree))
                            (and (string-search "unsaved changes" messages) 'unsaved)
                            (and (string-search "no function" messages) 'none))
                 (viz-tests--keys "q")
                 ;; Point is where it was.
                 (should (equal (list (buffer-name (window-buffer))
                                      (line-number-at-pos nil t))
                                (list "app.py" line))))))))
      (find-file (expand-file-name "app.py" dir))
      ;; Two lines on top: every function is two lines lower than the scan says.
      (insert "# one\n# two\n")
      (should (equal (funcall root-at 3) '("▾ leaf  app.py:1" nil nil)))
      (should (equal (funcall root-at 4 t) '("▾ leaf  app.py:1" nil nil)))
      (should (equal (funcall root-at 6) '("▾ entry  app.py:4" nil nil)))
      (should (equal (funcall root-at 1) '("▾ leaf  app.py:1" unsaved nil)))
      ;; The preview shows the unsaved text, and Enter goes to it.
      (narrow-to-region (point-min) (pos-eol))
      (viz-tests--open #'viz dir)
      (viz-tests--keys "j")
      (should (equal (viz-tests--preview) '(" app.py:3" "def leaf():" t)))
      (viz-tests--keys "RET")
      (should (equal (list (buffer-name) (line-number-at-pos)) '("app.py" 3)))
      ;; A line added inside a function: the lines below it still translate,
      ;; and the new line itself goes to the saved line above it.
      (revert-buffer t t)
      (goto-char (point-min))
      (forward-line 2)
      (insert "    x = 1\n")
      (should (equal (funcall root-at 7) '("▾ entry  app.py:4" nil nil)))
      (should (equal (funcall root-at 3) '("▾ leaf  app.py:1" unsaved nil)))
      ;; A function that was removed above: the ones below are found.
      (revert-buffer t t)
      (delete-region (point-min) (progn (goto-char (point-min)) (forward-line 3) (point)))
      (should (equal (funcall root-at 1) '("▾ entry  app.py:4" nil nil)))
      (set-buffer-modified-p nil))))

;;; Refresh

(defun viz-tests--refresh ()
  "Press r in the tree and wait for the scan."
  (viz-tests--keys "r")
  (should (string-search "[refreshing...]" (car (viz-tests--tree))))
  (should (viz-tests--wait
           (lambda () (not (string-search "[refreshing...]" (car (viz-tests--tree))))))))

(ert-deftest viz-refresh-keeps-rows-and-point ()
  (viz-tests--with-project dir
    (viz-tests--open #'viz dir)
    (viz-tests--keys "e j j l")
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] [ext] (4)" "▾ entry  app.py:4" "  • print [ext]"
                     "  ▾ leaf ×2  app.py:1" "    • helper ~  lib/util.zz:3")))
    ;; An edit put two lines above the functions of app.py, which changes
    ;; their ids, and took out the call of print.
    (viz-tests--write (expand-file-name "app.py" dir)
                      "# one\n# two\ndef leaf():\n    return helper()\n\n"
                      "def entry():\n    return leaf()\n\nentry()\n")
    (viz-tests--graph dir 2 "print")
    (viz-tests--refresh)
    (should (equal (viz-tests--tree)
                   '(" viz [Outgoing] [ext] (3)" "▾ entry  app.py:6"
                     "  ▾ leaf ×2  app.py:3" "    • helper ~  lib/util.zz:3")))
    ;; Point is still on leaf, now a line higher, and the preview has the
    ;; new text of the file.
    (should (equal (with-current-buffer "*viz*" (line-number-at-pos)) 2))
    (should (equal (viz-tests--preview) '(" app.py:3" "def leaf():" t)))
    ;; A scan that fails leaves the tree as it is.
    (viz-tests--write viz-bin "#!/bin/sh\nexit 3\n")
    (ert-with-message-capture messages
      (viz-tests--refresh)
      (should (string-search "viz: viz scan failed: exit code 3" messages)))
    (should (equal (length (viz-tests--tree)) 4))
    ;; So does one that cannot start,
    (let ((viz-bin (expand-file-name "missing" dir)))
      (should-error (viz-refresh) :type 'user-error))
    (should-not (string-search "refreshing" (car (viz-tests--tree))))
    ;; and one that another command stops.
    (viz-tests--write viz-bin "#!/bin/sh\nexec sleep 5\n")
    (viz-tests--keys "r")
    (should (string-search "[refreshing...]" (car (viz-tests--tree))))
    (viz-tests--write viz-bin "#!/bin/sh\nexit 3\n")
    (ert-with-message-capture messages
      (viz dir)
      (should (viz-tests--wait (lambda () (string-search "exit code 3" messages)))))
    (should-not (string-search "refreshing" (car (viz-tests--tree))))
    (should-not (viz-tests--leftovers))))

(ert-deftest viz-refresh-when-the-function-of-the-tree-is-gone ()
  (viz-tests--with-project dir
    (find-file (expand-file-name "app.py" dir))
    (viz-tests--open #'viz-cursor)
    (should (equal (cadr (viz-tests--tree)) "▾ leaf  app.py:1"))
    (viz-tests--graph dir 0 "leaf")
    (ert-with-message-capture messages
      (viz-tests--refresh)
      (should (string-search "viz: the function of this tree is gone" messages)))
    (should (equal (viz-tests--tree) '(" viz [Outgoing] (1)" "• entry  app.py:4")))
    ;; Without a tree, a refresh opens one.
    (viz-tests--keys "q")
    (viz-tests--open #'viz-refresh)
    (should (equal (cadr (viz-tests--tree)) "• entry  app.py:4"))))

(ert-deftest viz-tree-update-finds-functions-again ()
  (let ((moved
         (lambda (old-nodes new-nodes id)
           "The id that the node ID of OLD-NODES has among NEW-NODES."
           (let* ((old (viz-tests--index :nodes old-nodes))
                  (tree (viz-tree-create
                         old :roots (list (gethash id (viz-index-nodes old)))))
                  (path (viz-tree-update tree (viz-tests--index :nodes new-nodes)
                                         (list id))))
             (should (equal path (viz-tests--ids (viz-tree-roots tree))))
             (car path)))))
    ;; Two overloads changed places: each is found by its signature.
    (should (equal (funcall
                    moved
                    [(:id "f:3" :name "f" :file "o.cpp" :line 3 :signature "void f(int a)")
                     (:id "f:4" :name "f" :file "o.cpp" :line 4 :signature "void f(double a)")]
                    [(:id "f:3" :name "f" :file "o.cpp" :line 3 :signature "void f(double a)")
                     (:id "f:4" :name "f" :file "o.cpp" :line 4 :signature "void f(int a)")]
                    "f:4")
                   "f:3"))
    ;; The signature of one of them changed: the others keep theirs.
    (should (equal (funcall
                    moved
                    [(:id "f:3" :name "f" :file "o.cpp" :line 3 :signature "void f(int a)")
                     (:id "f:4" :name "f" :file "o.cpp" :line 4 :signature "void f(double a)")]
                    [(:id "f:1" :name "f" :file "o.cpp" :line 1 :signature "void f(double a)")
                     (:id "f:9" :name "f" :file "o.cpp" :line 9 :signature "void f(long a)")]
                    "f:3")
                   "f:9"))
    ;; A twin was added above: the nearest line wins.
    (should (equal (funcall
                    moved
                    [(:id "f:10" :name "f" :file "o.cpp" :line 10 :signature "f()")]
                    [(:id "f:2" :name "f" :file "o.cpp" :line 2 :signature "f()")
                     (:id "f:12" :name "f" :file "o.cpp" :line 12 :signature "f()")]
                    "f:10")
                   "f:12"))
    ;; A function of that name in another file is another function.
    (should-not (funcall
                 moved
                 [(:id "f:3" :name "f" :file "o.cpp" :line 3)]
                 [(:id "f:3" :name "f" :file "p.cpp" :line 3)]
                 "f:3"))))

(ert-deftest viz-cursor-on-a-real-project ()
  (skip-unless viz-tests--built)
  (viz-tests--with-dir dir
    (let ((viz-bin viz-tests--built)
          (viz-cache nil))
      (make-directory (expand-file-name ".git" dir))
      (find-file (viz-tests--write (expand-file-name "app.lua" dir)
                                   "local function leaf()\n  return 1\nend\n"
                                   "local function entry()\n  return leaf()\nend\n"
                                   "entry()\n"))
      (unwind-protect
          (progn
            (goto-char (point-min))
            (forward-line 4)
            (viz-tests--open #'viz-cursor)
            (should (equal (viz-tests--tree)
                           '(" viz [Outgoing] (2)" "▾ entry  app.lua:4"
                             "  • leaf  app.lua:1")))
            ;; A new first line changes the id of every function.
            (viz-tests--write (expand-file-name "app.lua" dir)
                              "-- header\nlocal function leaf()\n  return 1\nend\n"
                              "local function entry()\n  return leaf()\nend\n"
                              "entry()\n")
            (viz-tests--refresh)
            (should (equal (viz-tests--tree)
                           '(" viz [Outgoing] (2)" "▾ entry  app.lua:5"
                             "  • leaf  app.lua:2"))))
        (viz-quit)
        (kill-buffer "app.lua")))))

;;; Language server

(defun viz-tests--item (dir name kind line col end-line &optional file detail)
  "Return the call hierarchy item of NAME, a symbol of KIND, as a server gives it.
Its name is at LINE and COL, both from 0, of FILE, by default app.py of
DIR, and it ends on END-LINE."
  `(:name ,name :kind ,kind
    :uri ,(eglot-path-to-uri (expand-file-name (or file "app.py") dir))
    ,@(and detail `(:detail ,detail))
    :range (:start (:line ,line :character 0) :end (:line ,end-line :character 0))
    :selectionRange (:start (:line ,line :character ,col)
                     :end (:line ,line :character ,(+ col (length name))))))

(defun viz-tests--site (line col length)
  "Return the LSP range of LENGTH characters at LINE and COL, both from 0."
  `(:start (:line ,line :character ,col) :end (:line ,line :character ,(+ col length))))

(defmacro viz-tests--with-server (dir &rest body)
  "Run BODY in app.py of a project in DIR that a fake language server knows.
The scan knows that entry may call leaf and the external print, that
leaf may call helper, that other calls leaf and that logs calls two
external functions.  The server knows that entry calls leaf twice,
missed, which the scan did not see, the class Svc and print of a
library.  Some of its answers are not well formed."
  (declare (indent 1))
  `(viz-tests--with-dir ,dir
     (let* ((app (viz-tests--write
                  (expand-file-name "app.py" ,dir)
                  "def leaf():\n    return helper()\n\n"
                  "def entry():\n    print(leaf())\n"
                  "    return leaf() or missed() or Svc()\n\n"
                  "class Svc:\n    def __init__(self):\n        pass\n\n"
                  "def missed():\n    return Svc()\n\n"
                  "def other():\n    return leaf() or missed()\n\n"
                  "def logs():\n    log(dyn.process())\n"))
            (sibling (viz-tests--write (expand-file-name "b.py" ,dir)
                                       (make-string 20 ?\n) "def sib():\n    leaf()\n"))
            (entry (viz-tests--item ,dir "entry" 12 3 4 5))
            (leaf (viz-tests--item ,dir "leaf" 12 0 4 1))
            (uses (vector (viz-tests--site 4 10 4) (viz-tests--site 5 11 4)))
            (replies
             (viz-tests--write
              (expand-file-name "replies.json" ,dir)
              (json-serialize
               `((prepare:3:4 . [,entry])
                 (prepare:0:4 . [,leaf])
                 (prepare:11:4 . [,(viz-tests--item ,dir "missed" 12 11 4 12)])
                 (outgoingCalls:missed
                  . [(:to ,leaf :fromRanges [,(viz-tests--site 12 11 4)])])
                 (incomingCalls:__init__ . "silent")
                 (prepare:8:8 . [,(viz-tests--item ,dir "__init__" 9 8 8 9)])
                 ;; An item without a range, and a range that is none.
                 (prepare:14:4 . [(:name "other" :kind 2)
                                  ,(viz-tests--item ,dir "other" 12 14 4 15)])
                 (outgoingCalls:other
                  . [(:to ,leaf :fromRanges [,(viz-tests--site 15 11 4) "bad"])
                     (:to ,(viz-tests--item ,dir "missed" 12 11 4 12)
                          :fromRanges [,(viz-tests--site 15 21 6)])])
                 ;; A range over a whole call with another call in it.
                 (prepare:17:4 . [,(viz-tests--item ,dir "logs" 12 17 4 18)])
                 (outgoingCalls:logs
                  . [(:to ,(viz-tests--item ,dir "log" 12 9 4 9
                                            "/usr/lib/python3/logging.pyi" "logging")
                          :fromRanges [,(viz-tests--site 18 4 18)])])
                 ;; A file that no buffer visits.
                 (prepare:20:4 . [,(viz-tests--item ,dir "sib" 12 20 4 21 sibling)])
                 (outgoingCalls:sib
                  . [(:to ,leaf :fromRanges [,(viz-tests--site 21 4 4)])])
                 (outgoingCalls:__init__
                  . [(:to ,leaf :fromRanges [,(viz-tests--site 9 8 4)])])
                 (outgoingCalls:entry
                  . [(:to ,leaf :fromRanges ,uses)
                     (:to ,(viz-tests--item ,dir "missed" 12 11 4 12)
                          :fromRanges [,(viz-tests--site 5 21 6)])
                     ;; A class with the range of its name alone, as some
                     ;; servers give it.
                     (:to ,(let ((class (viz-tests--item ,dir "Svc" 5 7 6 7)))
                             (plist-put class :range (plist-get class :selectionRange)))
                          :fromRanges [,(viz-tests--site 5 33 3)])
                     (:to ,(viz-tests--item ,dir "print" 12 40 4 40
                                            "/usr/lib/python3/builtins.pyi" "builtins")
                          :fromRanges [,(viz-tests--site 4 4 5)])
                     ;; A call of another function named entry, to a function
                     ;; that the scan missed: no call site.
                     (:to ,(viz-tests--item ,dir "stranger" 12 2 4 3 sibling)
                          :fromRanges [])])
                 (incomingCalls:leaf
                  . [(:from ,entry :fromRanges ,uses)
                     ;; A caller outside of the project.
                     (:from ,(viz-tests--item ,dir "ext_caller" 12 11 4 12
                                              "/outside/proj/test.py")
                            :fromRanges [,(viz-tests--site 12 4 2)])
                     ;; A caller without a call site.
                     (:from ,(viz-tests--item ,dir "sib" 12 20 4 21 sibling)
                            :fromRanges [])])))))
            (graph
             (viz-tests--write
              (expand-file-name "graph.json" ,dir)
              (json-serialize
               `(:version 1 :root ,,dir
                 :nodes [(:id "entry" :name "entry" :file "app.py" :line 4 :end_line 6 :col 5)
                         (:id "leaf" :name "leaf" :file "app.py" :line 1 :end_line 2 :col 5)
                         (:id "init" :name "__init__" :qualified_name "Svc.__init__"
                              :kind "method" :file "app.py" :line 9 :end_line 10 :col 9)
                         (:id "helper" :name "helper" :file "lib/util.zz" :line 3 :col 13)
                         (:id "other" :name "other" :file "app.py" :line 15 :end_line 16
                              :col 5)
                         (:id "sib" :name "sib" :file "b.py" :line 21 :end_line 22 :col 5)
                         (:id "ghost" :name "ghost" :file "gone.py" :line 1 :col 5)
                         (:id "logs" :name "logs" :file "app.py" :line 18 :end_line 19
                              :col 5)
                         (:id "log" :name "log" :kind "external" :file :null :external t)
                         (:id "process" :name "process" :kind "external" :file :null
                              :external t)
                         (:id "print" :name "print" :kind "external" :file :null
                              :external t)]
                 :edges [(:caller_id "entry" :callee_id "print" :file "app.py" :line 5
                                     :col 5 :confidence "external")
                         (:caller_id "entry" :callee_id "leaf" :file "app.py" :line 5
                                     :col 11 :confidence "heuristic")
                         (:caller_id "leaf" :callee_id "helper" :file "app.py" :line 2
                                     :col 12 :confidence "heuristic")
                         (:caller_id "other" :callee_id "leaf" :file "app.py" :line 16
                                     :col 12 :confidence "exact")
                         (:caller_id "logs" :callee_id "log" :file "app.py" :line 19
                                     :col 5 :confidence "external")
                         (:caller_id "logs" :callee_id "process" :file "app.py" :line 19
                                     :col 13 :confidence "external")]
                 :entry_points ["entry"]))))
            (viz-bin (viz-tests--script ,dir (concat "cat " graph)))
            (viz-lsp-timeout 0.3)
            (eglot-server-programs
             `((python-mode . ("python3" ,(expand-file-name "tests/emacs/fake-lsp.py"
                                                            viz-tests--repo)
                               ,replies))))
            (eglot-sync-connect t))
       (find-file app)
       (call-interactively #'eglot)
       (unwind-protect (progn ,@body)
         (viz-quit)
         (with-current-buffer (get-file-buffer app)
           (set-buffer-modified-p nil)
           (when (eglot-current-server)
             (eglot-shutdown (eglot-current-server) nil 2))
           (kill-buffer))))))

(defun viz-tests--server-calls (index id mode)
  "Return what `viz-eglot-calls' gives for the node ID of INDEX and MODE.
Each edge shows as (LINE COL NAME FROM-SERVER), with the qualified name
of the function at its other end."
  (let (result)
    (viz-eglot-calls index (gethash id (viz-index-nodes index)) mode
                     (lambda (edges) (setq result (list edges))))
    (should (viz-tests--wait (lambda () result) 5))
    (mapcar (lambda (edge)
              (list (viz-edge-line edge) (viz-edge-col edge)
                    (viz-node-qname (if (eq mode 'incoming)
                                        (viz-edge-caller edge)
                                      (viz-edge-callee edge)))
                    (viz-edge-lsp edge)))
            (car result))))

(ert-deftest viz-eglot-merges-the-calls-of-the-server ()
  (skip-unless (executable-find "python3"))
  (viz-tests--with-server dir
    (let ((index (cadr (viz-tests--scan dir))))
      ;; The server's calls come in place of the scan's guesses: print is
      ;; the one of the library, the class is its constructor, and the
      ;; function that the scan missed has a node now.  The call without a
      ;; call site is left out, and its function gets no node.
      (should (equal (viz-tests--server-calls index "entry" 'outgoing)
                     '((5 5 "builtins::print" t) (5 11 "leaf" t) (6 12 "leaf" t)
                       (6 22 "missed" t) (6 34 "Svc.__init__" t))))
      (should-not (seq-some (lambda (id) (string-search "stranger" id))
                            (hash-table-keys (viz-index-nodes index))))
      ;; A caller outside of the project is an external node, the caller that
      ;; only the scan knows stays, and one without a call site is at its line.
      (should (equal (viz-tests--server-calls index "leaf" 'incoming)
                     '((13 5 "test::ext_caller" t) (5 11 "entry" t) (6 12 "entry" t)
                       (16 12 "other" nil) (21 1 "sib" t))))
      ;; A call with a range of a wrong shape is left out, and so the scan's
      ;; edge to that function stays.
      (should (equal (viz-tests--server-calls index "other" 'outgoing)
                     '((16 12 "leaf" nil) (16 22 "missed" t))))
      ;; The server's call replaces the scan's guess at the same call, and
      ;; not the guess at another call inside its range.
      (should (equal (viz-tests--server-calls index "logs" 'outgoing)
                     '((19 5 "logging::log" t) (19 13 "process" nil))))
      ;; A file that no buffer visits is asked about through the server of
      ;; a buffer of the same kind of file.
      (should (equal (viz-tests--server-calls index "sib" 'outgoing)
                     '((22 5 "leaf" t))))
      ;; The function that only the server knows can be asked about too.
      (should (equal (viz-tests--server-calls index "lsp::app.py::missed:12" 'outgoing)
                     '((13 12 "leaf" t))))
      ;; Nothing to add: no answer in time, a file without a server, a file
      ;; that is gone, an external function, and a buffer whose lines are not
      ;; those of the scan.
      (should-not (viz-tests--server-calls index "init" 'incoming))
      (should-not (viz-tests--server-calls index "helper" 'outgoing))
      (should-not (viz-tests--server-calls index "ghost" 'outgoing))
      (should-not (viz-tests--server-calls index "print" 'outgoing))
      (should-not (seq-filter (lambda (buffer)
                                (string-prefix-p " *viz-eglot*" (buffer-name buffer)))
                              (buffer-list)))
      (insert "# unsaved\n")
      (should-not (viz-tests--server-calls index "entry" 'outgoing)))))

(ert-deftest viz-eglot-points-the-server-at-the-name ()
  "The position that is sent to the server is that of the declared name."
  (viz-tests--with-dir dir
    (let ((file (viz-tests--write
                 (expand-file-name "a.cpp" dir)
                 "static int\n"
                 "knr_style(int x) { return x; }\n"
                 "Widget::Widget() {}\n"
                 "struct node *node(int v) { return nullptr; }\n"
                 "/* 🚀 */ void café() {}\n"
                 "class X { get get() { return 1; } };\n"
                 "MACRO(x) int macro(int x) { return x; }\n")))
      (pcase-dolist (`(,name ,line ,end ,want . ,column)
                     '(("knr_style" 1 2 (1 0))    ; the name is on the next line
                       ("Widget" 3 3 (2 8))       ; not the class before `::'
                       ("node" 4 4 (3 13))        ; not the type of the same name
                       ("café" 5 5 (4 14))        ; in UTF-16 units
                       ("café" 5 5 (4 16) . eglot-utf-8-linepos)
                       ("get" 6 6 (5 14))         ; not the keyword of the same name
                       ("macro" 7 7 (6 13))       ; not MACRO
                       ("<module>" 1 7 nil)
                       ("not_here" 3 3 nil)       ; the line is another one now
                       ("Widget" 30 30 nil)))     ; the file is shorter now
        (should (equal (list name
                             (viz-eglot--with-files
                               (viz-eglot--position
                                file
                                (viz-node-create :name name :line line :end-line end
                                                 :col 1)
                                (or column #'eglot-utf-16-linepos))))
                       (list name (and want (list :line (car want)
                                                  :character (cadr want))))))))))

(ert-deftest viz-tree-shows-the-calls-of-the-server ()
  (skip-unless (executable-find "python3"))
  (viz-tests--with-server dir
    (let* ((with-server '(" viz [Outgoing] (4)" "▾ entry  app.py:4"
                          "  ▸ leaf ×2 [LSP]  app.py:1" "  • missed [LSP]  app.py:12"
                          "  • Svc.__init__ [LSP]  app.py:9"))
           (with-missed '(" viz [Outgoing] (5)" "▾ entry  app.py:4"
                          "  ▸ leaf ×2 [LSP]  app.py:1" "  ▾ missed [LSP]  app.py:12"
                          "    ▸ leaf [LSP]  app.py:1" "  • Svc.__init__ [LSP]  app.py:9"))
           (shows (lambda (tree)
                    (viz-tests--wait (lambda () (equal (viz-tests--tree) tree)) 5)))
           (stays (lambda (tree)
                    "TREE comes to show, and no later answer changes it."
                    (and (funcall shows tree)
                         (not (viz-tests--wait
                               (lambda () (not (equal (viz-tests--tree) tree)))
                               0.5))))))
      ;; The only root is expanded, so the server is asked about it.
      (viz-tests--open #'viz dir)
      (should (funcall shows with-server))
      ;; The scan does not know missed at all.  The server knows its calls,
      ;; and the row that the user wanted expanded expands with the answer.
      (viz-tests--keys "j j l")
      (should (funcall shows with-missed))
      ;; After a refresh the server is asked again, also about the row that
      ;; only the server knows.
      (viz-tests--refresh)
      (should (funcall shows with-missed))
      ;; A row that the user left before its answer stays collapsed.
      (viz-tests--keys "M-< j j j j l h")
      (should (funcall stays (append (butlast with-missed)
                                     '("  ▸ Svc.__init__ [LSP]  app.py:9"))))
      ;; So does a row whose answer comes after a change of direction and
      ;; back, which collapses every row but the root.
      (viz-tests--refresh)
      (should (funcall shows with-missed))
      (viz-tests--keys "M-< j j j j l i o")
      (should (funcall stays '(" viz [Outgoing] (4)" "▾ entry  app.py:4"
                               "  ▸ leaf ×2 [LSP]  app.py:1"
                               "  ▸ missed [LSP]  app.py:12"
                               "  ▸ Svc.__init__ [LSP]  app.py:9")))
      ;; An answer that has nothing to add leaves the calls of the scan.
      (viz-tests--keys "j l")
      (should (funcall stays '(" viz [Outgoing] (5)" "▾ entry  app.py:4"
                               "  ▾ leaf ×2 [LSP]  app.py:1"
                               "    • helper ~  lib/util.zz:3"
                               "  ▸ missed [LSP]  app.py:12"
                               "  ▸ Svc.__init__ [LSP]  app.py:9")))
      ;; A redraw for an answer leaves the preview where the user put it.
      (viz-tests--keys "q")
      (viz-tests--open #'viz dir)
      (with-selected-window (get-buffer-window "*viz-preview*")
        (goto-char (point-max)))
      (should (funcall shows with-server))
      (should (= (window-point (get-buffer-window "*viz-preview*"))
                 (with-current-buffer "*viz-preview*" (point-max))))
      ;; Without the option, the tree shows the scan alone.
      (viz-tests--keys "q")
      (let ((viz-lsp nil))
        (viz-tests--open #'viz dir)
        (should (funcall stays '(" viz [Outgoing] (2)" "▾ entry  app.py:4"
                                 "  ▸ leaf ~  app.py:1")))))))

(ert-deftest viz-loads-without-eglot ()
  "The package does not load eglot: only a user of eglot pays for it."
  (with-temp-buffer
    (call-process (expand-file-name invocation-name invocation-directory) nil t nil
                  "--batch" "-Q" "-L" (expand-file-name "emacs" viz-tests--repo)
                  "--eval" "(progn (require 'viz) (princ (list (featurep 'eglot) \
(featurep 'viz-eglot) (boundp 'viz-lsp-timeout))))")
    (should (equal (buffer-string) "(nil nil t)"))))

(provide 'viz-tests)
;;; viz-tests.el ends here
