;;; viz-cli.el --- Run the viz CLI and index its call graph  -*- lexical-binding: t; -*-

;; Copyright (c) 2026 Kayra Bulbul
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Finds the `viz' binary and the project root, runs `viz scan' as an
;; asynchronous process and indexes the graph it prints.  The JSON is
;; read in slices on a timer, so a large graph never blocks the editor.

;;; Code:

(require 'cl-lib)
(require 'subr-x)

(defgroup viz nil
  "Call graph of a project as an interactive tree."
  :group 'tools
  :prefix "viz-")

(defcustom viz-bin nil
  "The viz binary, or nil to find it.
When nil, viz uses `viz' from `exec-path', and otherwise the binary
that `cargo build --release' left in the checkout of this package."
  :type '(choice (const :tag "Find it" nil) file))

(defcustom viz-cache t
  "Whether `viz scan' may reuse the graph that it saved on disk."
  :type 'boolean)

(defcustom viz-scan-timeout 30
  "Seconds after which a scan is stopped."
  :type 'number)

(defcustom viz-lsp-timeout 0.8
  "Seconds to wait for an answer of the language server."
  :type 'number)

(defcustom viz-root-markers
  '(".git" "Cargo.toml" "go.mod" "package.json" "pyproject.toml"
    "global.json" "compile_commands.json" "ols.json" ".stylua.toml")
  "File names that mark a project root.
A `.git' above a file wins over the other markers, which also mark the
members of a workspace."
  :type '(repeat string))

(cl-defstruct (viz-node (:constructor viz-node-create) (:copier nil))
  "A function of the graph.  An external one has no FILE."
  id name qname kind file line end-line col signature external)

(cl-defstruct (viz-edge (:constructor viz-edge-create) (:copier nil))
  "A call of the node CALLEE at LINE and COL of the node CALLER's file."
  caller callee line col confidence lsp)

(cl-defstruct (viz-index (:constructor viz-index-create) (:copier nil))
  "The graph of the project at ROOT.
NODES maps an id to its node and BY-FILE a file to its nodes in order
of position.  OUT and IN map a node to (SORTED . EDGES)."
  root
  (nodes (make-hash-table :test 'equal))
  (by-file (make-hash-table :test 'equal))
  project-nodes
  (out (make-hash-table :test 'eq))
  (in (make-hash-table :test 'eq))
  entry-points)

(defconst viz-cli--file (or load-file-name buffer-file-name)
  "This file as it was loaded, which leads to the checkout it is in.")

(defconst viz-cli--slice 0.01
  "Seconds of reading a graph before the editor gets to handle input.")

;;; Paths

(defun viz-cli-bin ()
  "Return the viz binary to run, or signal a `user-error'."
  (if (and viz-bin (not (equal viz-bin "")))
      (or (executable-find viz-bin)
          (user-error "viz: configured viz binary is not executable: %s" viz-bin))
    ;; <checkout>/emacs/viz-cli.el, which a package manager may link to.
    (let ((checkout (and viz-cli--file
                         (file-name-directory
                          (directory-file-name
                           (file-name-directory
                            (file-truename
                             (concat (file-name-sans-extension viz-cli--file) ".el"))))))))
      (or (executable-find "viz")
          (and checkout
               (cl-find-if #'file-executable-p
                           (list (expand-file-name "target/release/viz" checkout)
                                 (expand-file-name "target/debug/viz" checkout))))
          (user-error "viz: no viz binary on PATH or in the package checkout %s"
                      "(run `cargo build --release' there)")))))

(defun viz-cli-root (&optional buffer)
  "Return the project root for BUFFER, by `viz-root-markers'.
The search starts at the buffer's file, or at its directory when it
visits none.  A `.git' wins over a closer marker of another kind, but
one in the home directory does not."
  (let* ((buffer (or buffer (current-buffer)))
         (dir (file-truename
               (or (buffer-file-name buffer)
                   (buffer-local-value 'default-directory buffer))))
         (git (member ".git" viz-root-markers))
         (home (directory-file-name (file-truename "~")))
         nearest)
    ;; A new file may be in a directory that does not exist yet.
    (while (not (file-directory-p dir))
      (setq dir (file-name-directory (directory-file-name dir))))
    (setq dir (directory-file-name dir))
    (let ((start dir))
      (catch 'root
        (while dir
          (when (and git (file-exists-p (expand-file-name ".git" dir)))
            (throw 'root (if (equal dir home) (or nearest dir) dir)))
          (unless nearest
            (when (cl-some (lambda (marker)
                             (and (not (equal marker ".git"))
                                  (file-exists-p (expand-file-name marker dir))))
                           viz-root-markers)
              (setq nearest dir)))
          (when (and nearest (not git))
            (throw 'root nearest))
          (let ((parent (directory-file-name (file-name-directory dir))))
            (setq dir (unless (equal parent dir) parent))))
        (or nearest start)))))

(defun viz-cli-relative (root path)
  "Return PATH relative to the directory ROOT, or nil when it is outside.
Symbolic links in both are followed first."
  (let ((root (file-name-as-directory (file-truename root)))
        (path (file-truename path)))
    (and (string-prefix-p root path)
         (> (length path) (length root))
         (substring path (length root)))))

;;; Unsaved edits

(defun viz-cli-line-map (buffer)
  "Return a function that translates lines between BUFFER and its saved file.
The scan read the saved file.  Called with a line of BUFFER, the
function returns (LINE . EXACT) for the file; with a second argument
that is non-nil, it takes a line of the file and returns that of BUFFER.

The lines above the first unsaved edit and below the last one translate
exactly, and all between them count as one edit.  A line among the edits
gives the line at the same place in the other text, or the line above
the edit when the other text has nothing there, and EXACT is nil unless
both texts have as many lines there.  Without unsaved edits, or when
BUFFER is nil, every line is its own translation."
  (let ((file (and buffer (buffer-file-name buffer)))
        above below buffer-lines file-lines)
    (when (and file (buffer-modified-p buffer)
               (file-regular-p file) (file-readable-p file))
      (with-temp-buffer
        (let ((saved (current-buffer))
              (case-fold-search nil)
              ;; A last line counts as a line with or without its newline,
              ;; and a text without any character is one empty line.
              (end-in-newline (lambda ()
                                (goto-char (point-max))
                                (when (or (bobp) (not (bolp))) (insert "\n"))
                                (count-lines (point-min) (point-max)))))
          (insert-file-contents file)
          (setq file-lines (funcall end-in-newline))
          (with-temp-buffer
            (insert (with-current-buffer buffer
                      (save-restriction
                        (widen)
                        (buffer-substring-no-properties (point-min) (point-max)))))
            (setq buffer-lines (funcall end-in-newline))
            (when-let* ((size (buffer-size))
                        (saved-size (buffer-size saved))
                        (same (abs (compare-buffer-substrings nil nil nil saved nil nil)))
                        ((not (zerop same)))
                        ;; The whole lines that both texts start with, in
                        ;; characters, and the characters that both end
                        ;; with, found by halving.
                        (head (progn (goto-char same)
                                     (1- (pos-bol))))
                        (tail (let ((low 0)
                                    (high (- (min size saved-size) head)))
                                (while (< low high)
                                  (let ((mid (/ (+ low high 1) 2)))
                                    (if (zerop (compare-buffer-substrings
                                                nil (- size mid -1) (1+ size)
                                                saved (- saved-size mid -1)
                                                (1+ saved-size)))
                                        (setq low mid)
                                      (setq high (1- mid)))))
                                low)))
              (setq above (1- (line-number-at-pos)))
              ;; Of that end, the lines that start in it in both texts.
              (goto-char (- (point-max) tail))
              (setq below (- (count-lines (point) (point-max))
                             (if (and (bolp)
                                      (with-current-buffer saved
                                        (goto-char (- (point-max) tail))
                                        (bolp)))
                                 0 1))))))))
    (lambda (line &optional to-buffer)
      (if (not above)
          (cons line t)
        (let* ((from (if to-buffer file-lines buffer-lines))
               (to (if to-buffer buffer-lines file-lines))
               (edited (- to above below)))
          (cond ((<= line above) (cons line t))
                ;; Below the edits, and so is a line after the last one.
                ((> line (- from below)) (cons (+ line (- to from)) t))
                (t (cons (max 1 (+ above (min (- line above) edited)))
                         (= edited (- from above below))))))))))

;;; Index

(defun viz-cli-sort-edges (edges mode)
  "Return the list EDGES in the order of their call sites, changing it.
MODE is `outgoing' or `incoming'; callers come by file first."
  (sort edges :in-place t
        :key (if (eq mode 'incoming)
                 (lambda (edge)
                   (let ((caller (viz-edge-caller edge)))
                     (list (or (viz-node-file caller) "") (viz-edge-line edge)
                           (viz-edge-col edge) (viz-node-id caller))))
               (lambda (edge)
                 (let ((callee (viz-edge-callee edge)))
                   (list (viz-edge-line edge) (viz-edge-col edge)
                         (viz-node-qname callee) (viz-node-id callee)))))))

(defun viz-cli-edges (index node mode &optional unsorted)
  "Return the calls that the scan found for NODE in INDEX.
MODE is `outgoing' for the calls it makes or `incoming' for the calls
of it.  They are sorted by call site on first use, unless UNSORTED."
  (let ((cell (gethash node (if (eq mode 'incoming)
                                (viz-index-in index)
                              (viz-index-out index)))))
    (unless (or unsorted (car cell) (null cell))
      (setcdr cell (viz-cli-sort-edges (cdr cell) mode))
      (setcar cell t))
    (cdr cell)))

(defun viz-cli-node-at (index file line &optional col)
  "Return the innermost node of INDEX around LINE and COL of FILE.
Both start at 1.  FILE is absolute or relative to the root.  The
`<module>' node of a file's top-level code only counts when no
definition holds the position."
  (let* ((by-file (viz-index-by-file index))
         (nodes (or (gethash file by-file)
                    (gethash (viz-cli-relative (viz-index-root index) file) by-file)))
         best best-rank module)
    ;; Nodes are in order of position: none after LINE can hold it.
    (cl-loop
     for node in nodes
     for start = (viz-node-line node)
     for end = (max start (viz-node-end-line node))
     until (> start line)
     when (and (> start 0) (<= line end))
     do (if (equal (viz-node-name node) "<module>")
            (setq module node)
          ;; The smallest rank wins, and the first node on a tie:
          ;; 1. starts on LINE at or before COL: the last such, then the shortest;
          ;; 2. starts on LINE after COL: the first such, then the shortest;
          ;; 3. started above: the shortest, then the one that starts last.
          (let* ((span (- end start))
                 (node-col (viz-node-col node))
                 (rank (cond ((< start line) (list 3 span (- start) (- node-col)))
                             ((or (null col) (<= node-col col)) (list 1 (- node-col) span))
                             (t (list 2 node-col span)))))
            (when (or (null best) (value< rank best-rank))
              (setq best node best-rank rank)))))
    (or best module)))

(defun viz-cli--link (edge node table)
  "Add EDGE to the edges of NODE in TABLE."
  (push edge (cdr (or (gethash node table)
                      (puthash node (list nil) table)))))

(defun viz-cli--add (index list item seen)
  "Add ITEM, an element of the JSON's LIST, to INDEX.
SEEN holds the entry points that were added."
  (let ((nodes (viz-index-nodes index)))
    (pcase list
      ("nodes"
       (let* ((id (plist-get item :id))
              (name (or (plist-get item :name) id))
              (file (plist-get item :file))
              (line (or (plist-get item :line) 0))
              (node (viz-node-create
                     :id id :name name :file file :line line
                     :qname (or (plist-get item :qualified_name) name)
                     :kind (or (plist-get item :kind) "function")
                     :end-line (or (plist-get item :end_line) line)
                     :col (or (plist-get item :col) 0)
                     :signature (or (plist-get item :signature) "")
                     :external (eq (plist-get item :external) t))))
         (puthash id node nodes)
         (when (and file (not (viz-node-external node)))
           (push node (gethash file (viz-index-by-file index))))))
      ("edges"
       (let ((caller (gethash (plist-get item :caller_id) nodes))
             (callee (gethash (plist-get item :callee_id) nodes)))
         (when (and caller callee)
           (let ((edge (viz-edge-create
                        :caller caller :callee callee
                        :line (or (plist-get item :line) 0)
                        :col (or (plist-get item :col) 0)
                        :confidence (intern (or (plist-get item :confidence)
                                                "heuristic")))))
             (viz-cli--link edge caller (viz-index-out index))
             (viz-cli--link edge callee (viz-index-in index))))))
      ("entry_points"
       (when-let* ((node (gethash item nodes))
                   ((not (gethash node seen))))
         (puthash node t seen)
         (push node (viz-index-entry-points index)))))))

(defun viz-cli--loader (root)
  "Return a function that reads the JSON after point into an index.
It reads a part of it on each call, and returns nil until the index is
complete.  ROOT is the scanned directory."
  (let ((index (viz-index-create :root root))
        (seen (make-hash-table :test 'eq))
        (parse (lambda ()
                 (json-parse-buffer :object-type 'plist :null-object nil
                                    :false-object nil)))
        list lists version files unsorted (phase 'json))
    (lambda ()
      (pcase phase
        ('json
         (dotimes (_ 512)
           (skip-chars-forward " \t\r\n,")
           (cond
            ((not (eq phase 'json)))
            (list                       ; inside the list of that key
             (if (eq (char-after) ?\])
                 (progn (forward-char) (setq list nil))
               (viz-cli--add index list (funcall parse) seen)))
            ((eq (char-after) ?{) (forward-char))
            ((eq (char-after) ?})
             (unless (eql version 1)
               (error "unsupported viz graph schema version: %s" version))
             (unless (and (member "nodes" lists) (member "edges" lists))
               (error "invalid viz JSON output: missing nodes or edges array"))
             (setf (viz-index-entry-points index)
                   (nreverse (viz-index-entry-points index)))
             (setq files (sort (hash-table-keys (viz-index-by-file index)))
                   unsorted files
                   phase 'sort))
            (t
             (let ((key (funcall parse)))
               (skip-chars-forward " \t\r\n:")
               (if (eq (char-after) ?\[)
                   (progn (forward-char) (push key lists) (setq list key))
                 (let ((value (funcall parse)))
                   (pcase key
                     ("version" (setq version value))
                     ("root" (when (stringp value)
                               (setf (viz-index-root index)
                                     (directory-file-name
                                      (file-truename value)))))))))))))
        ('sort
         (let ((by-file (viz-index-by-file index)))
           (if-let* ((file (pop unsorted)))
               (puthash file
                        (sort (gethash file by-file) :in-place t
                              :key (lambda (node)
                                     (list (viz-node-line node) (viz-node-col node)
                                           (viz-node-end-line node) (viz-node-id node))))
                        by-file)
             (setf (viz-index-project-nodes index)
                   (cl-loop for file in files append (gethash file by-file)))
             (setq phase 'done)))))
      (and (eq phase 'done) index))))

;;; Scan

(defun viz-cli--cleanup (proc)
  "Stop the scan PROC and delete what it holds."
  (cancel-timer (process-get proc 'timer))
  (dolist (p (list proc (process-get proc 'stderr)))
    (let ((buffer (process-buffer p)))
      (delete-process p)
      (kill-buffer buffer))))

(defun viz-cli-cancel (proc)
  "Stop the scan PROC.  Its callback is not called."
  (unless (process-get proc 'done)
    (process-put proc 'done t)
    (viz-cli--cleanup proc)))

(defun viz-cli--finish (proc err index)
  "End the scan PROC and give ERR and INDEX to its callback."
  (process-put proc 'done t)
  (viz-cli--cleanup proc)
  (funcall (process-get proc 'callback) err index))

(defun viz-cli--drive (proc step)
  "Call STEP on the output of PROC for one slice of time.
Go on in a timer until STEP returns the index, then finish the scan."
  (unless (process-get proc 'done)
    (let* ((end (+ (float-time) viz-cli--slice))
           (result
            (condition-case err
                (with-current-buffer (process-buffer proc)
                  (let (index)
                    (while (and (not (setq index (funcall step)))
                                (< (float-time) end)))
                    index))
              (json-error (format "failed to read viz JSON output: %s"
                                  (error-message-string err)))
              (error (error-message-string err)))))
      (cond ((stringp result) (viz-cli--finish proc result nil))
            (result (viz-cli--finish proc nil result))
            (t (run-with-timer 0 nil #'viz-cli--drive proc step))))))

(defun viz-cli--sentinel (proc _event)
  "Report the failure of the scan PROC, or start to read its graph."
  (unless (or (process-live-p proc) (process-get proc 'done))
    (cancel-timer (process-get proc 'timer))
    (let ((code (process-exit-status proc))
          (stderr (process-get proc 'stderr)))
      (cond
       ((/= code 0)
        ;; Emacs has read what the process printed, but maybe not its errors.
        (while (accept-process-output stderr 0.05))
        ;; A timer may have cancelled the scan during that wait.
        (unless (process-get proc 'done)
          (let ((text (with-current-buffer (process-buffer stderr)
                        (string-limit (string-trim (buffer-string)) 512))))
            (viz-cli--finish
             proc
             (cond ((eq (process-status proc) 'signal)
                    (format "viz scan terminated by signal %d%s" code
                            (if (equal text "") "" (concat ": " text))))
                   ((equal text "") (format "viz scan failed: exit code %d" code))
                   (t (concat "viz scan failed: " text)))
             nil))))
       ((zerop (buffer-size (process-buffer proc)))
        (viz-cli--finish proc "viz scan returned empty output" nil))
       (t
        (with-current-buffer (process-buffer proc)
          (goto-char (point-min)))
        (viz-cli--drive proc (viz-cli--loader (process-get proc 'root))))))))

(defun viz-cli-scan (root callback)
  "Run `viz scan' on the directory ROOT without blocking, and index its graph.
CALLBACK is called later with an error message and nil, or with nil and
the `viz-index'.  Return the process, which `viz-cli-cancel' stops."
  (let ((bin (viz-cli-bin))
        (root (directory-file-name (file-truename root)))
        (timeout viz-scan-timeout))
    (unless (file-directory-p root)
      (user-error "viz: project root is not a directory: %s" root))
    (let* ((default-directory (file-name-as-directory root))
           (stdout (generate-new-buffer " *viz-scan*" t))
           (stderr (make-pipe-process
                    :name "viz-stderr" :noquery t :sentinel #'ignore
                    :buffer (generate-new-buffer " *viz-scan-stderr*" t)))
           proc)
      (unwind-protect
          (setq proc (make-process
                      :name "viz" :buffer stdout :stderr stderr :noquery t
                      :command `(,bin "scan" ,root
                                 ,@(unless viz-cache '("--no-cache")))
                      :coding 'no-conversion :connection-type 'pipe
                      :sentinel #'viz-cli--sentinel))
        (unless proc                    ; the program did not start
          (kill-buffer stdout)
          (kill-buffer (process-buffer stderr))))
      (with-current-buffer stdout
        (set-buffer-multibyte nil))
      (process-put proc 'root root)
      (process-put proc 'stderr stderr)
      (process-put proc 'callback callback)
      (process-put proc 'timer
                   (run-with-timer
                    timeout nil
                    (lambda ()
                      (viz-cli--finish
                       proc (format "viz scan timed out after %s seconds" timeout)
                       nil))))
      proc)))

(provide 'viz-cli)
;;; viz-cli.el ends here
