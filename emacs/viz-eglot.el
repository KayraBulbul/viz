;;; viz-eglot.el --- Calls from the language server, for viz  -*- lexical-binding: t; -*-

;; Copyright (c) 2026 Kayra Bulbul
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Asks the language server that eglot runs for the calls of a function,
;; and merges its answer over the calls that the scan found.  The server
;; knows types, so it confirms best guesses and finds calls that reading
;; the syntax misses.

;;; Code:

(require 'cl-lib)
(require 'eglot)
(require 'viz-cli)

(defconst viz-eglot--max-size (* 2 1024 1024)
  "Size in bytes above which a file is not read.")

(defvar viz-eglot--files nil
  "The texts that `viz-eglot--in-file' looked up, after a first nil.
Each is (PATH BUFFER . TEMPORARY), with a nil BUFFER for a file that
cannot be read.")

;;; Text of files

(defmacro viz-eglot--with-files (&rest body)
  "Run BODY, then delete the buffers that `viz-eglot--in-file' made for it."
  (declare (indent 0))
  `(let ((viz-eglot--files (list nil)))
     (unwind-protect (progn ,@body)
       (dolist (entry (cdr viz-eglot--files))
         (when (cddr entry)
           (kill-buffer (cadr entry)))))))

(defun viz-eglot--text (path)
  "Return (PATH BUFFER . TEMPORARY) with the text of the file PATH.
BUFFER is the one that visits PATH, or a new one, or nil when the file
cannot be read or is too large."
  (if-let* ((visiting (find-buffer-visiting path)))
      (list path visiting)
    (let ((buffer (generate-new-buffer " *viz-eglot*" t)))
      (if (condition-case nil
              (and (file-regular-p path)
                   (<= (file-attribute-size (file-attributes (file-truename path)))
                       viz-eglot--max-size)
                   (with-current-buffer buffer
                     (insert-file-contents path)))
            (file-error nil))
          (cons path (cons buffer t))
        (kill-buffer buffer)
        (list path nil)))))

(defun viz-eglot--in-file (path function)
  "Call FUNCTION with point at the start of the text of the file PATH.
Return its value, or nil when PATH is nil or cannot be read.  This is
for use inside `viz-eglot--with-files'."
  (when-let* ((path)
              (entry (or (assoc path (cdr viz-eglot--files))
                         (car (push (viz-eglot--text path) (cdr viz-eglot--files)))))
              (buffer (cadr entry)))
    (with-current-buffer buffer
      (save-excursion
        (save-restriction
          (widen)
          (goto-char (point-min))
          (funcall function))))))

(defun viz-eglot--goto (line col)
  "Go to LINE and to the byte COL of it, both from 1, in the current text.
Return nil when the text has no such line."
  (when (zerop (forward-line (1- line)))
    (goto-char (min (pos-eol)
                    (or (byte-to-position (+ (position-bytes (point)) (max col 1) -1))
                        (pos-eol))))))

(defun viz-eglot--col (path position move)
  "Return the byte column, from 1, of the LSP POSITION in the file PATH.
MOVE is the server's function that goes to a column of its positions."
  (or (viz-eglot--in-file
       path (lambda ()
              (when (and (zerop (forward-line (plist-get position :line)))
                         (not (eobp)))
                (funcall move (plist-get position :character))
                (1+ (- (position-bytes (point)) (position-bytes (pos-bol)))))))
      (1+ (plist-get position :character))))

(defun viz-eglot--balanced (open close limit)
  "Return the position after the CLOSE that matches the OPEN at point.
Look no further than LIMIT.  Return nil when there is no match."
  (save-excursion
    (let ((depth 0) found)
      (while (and (not found) (< (point) limit))
        (cond ((eq (char-after) open) (cl-incf depth))
              ((eq (char-after) close) (cl-decf depth)))
        (forward-char)
        (when (zerop depth)
          (setq found (point))))
      found)))

;;; Names

(defconst viz-eglot--ident "[:alnum:]_$[:nonascii:]"
  "The characters of an identifier, for a bracket expression.")

(defun viz-eglot--normalize (name)
  "Return the symbol NAME of a language server without its parameters.
`Widget::Widget(int)' gives `Widget::Widget', `Box<T>.Put<U>' gives
`Box.Put' and the C# indexer `this[int]' gives `this[]'.  The C++
operators `operator()' and `operator<' stay as they are."
  (let ((name (string-trim (or name "")))
        (case-fold-search nil))
    (if (not (string-match-p "[<([]" name))
        name
      (with-temp-buffer
        (insert name)
        (cl-flet ((drop (regexp open close keep)
                    (goto-char (point-min))
                    (while (re-search-forward regexp nil t)
                      (when-let* (((eq (char-after) open))
                                  (end (viz-eglot--balanced open close (point-max))))
                        (delete-region (point) end)
                        (insert keep)))))
          (drop "\\_<this" ?\[ ?\] "[]")
          (unless (string-search "operator<" name)
            (drop (format "[%s]" viz-eglot--ident) ?< ?> "")))
        (goto-char (point-min))
        (if (and (not (string-search "operator()" name))
                 (search-forward "(" nil t)
                 (> (point) 2))
            (string-trim (buffer-substring (point-min) (1- (point))))
          (buffer-string))))))

(defun viz-eglot--leaf (name)
  "Return the last part of the qualified NAME, after `::' or a dot."
  (cond ((string-match ".*::\\([^:]+\\)\\'" name) (match-string 1 name))
        ((string-match ".*\\.\\([^.]+\\)\\'" name) (match-string 1 name))
        (t name)))

(defun viz-eglot--last-word (name)
  "Return the last word of NAME: `static Foo' gives `Foo'."
  (car (last (split-string name "[ \t\n]" t))))

(defun viz-eglot--names-p (item-name node)
  "Return non-nil when ITEM-NAME, of a language server, names NODE."
  (let* ((item (viz-eglot--normalize item-name))
         (item-leaf (viz-eglot--last-word (viz-eglot--leaf item)))
         (name (viz-eglot--normalize (viz-node-name node)))
         (qname (viz-eglot--normalize (viz-node-qname node)))
         (leaf (viz-eglot--last-word
                (viz-eglot--leaf (if (equal qname "") name qname)))))
    (and (not (equal item ""))
         (or (equal item name)
             (equal item qname)
             (equal item-leaf name)
             (and leaf (equal item-leaf leaf))))))

;;; Where to ask

(defun viz-eglot--name-on-line (name from)
  "Return (POSITION . SCORE) of the best NAME on this line, from FROM on.
NAME counts as a whole word only.  One that a call or a definition
follows scores high, one that qualifies another name scores low, and the
first one wins a tie.  Without any after FROM, look at the whole line."
  (let ((eol (pos-eol))
        (ident (format "[%s]" viz-eglot--ident))
        (case-fold-search nil)
        best)
    (cl-flet ((scan (from)
                (goto-char from)
                (while (search-forward name eol t)
                  (let ((start (match-beginning 0)))
                    (unless (or (and (> start (pos-bol))
                                     (string-match-p ident (string (char-before start))))
                                (and (< (point) eol)
                                     (string-match-p ident (string (char-after)))))
                      (let ((score
                             (save-excursion
                               (skip-chars-forward " \t" eol)
                               (cond
                                ((or (looking-at "::")
                                     (when-let* (((eq (char-after) ?<))
                                                 (end (viz-eglot--balanced ?< ?> eol)))
                                       (save-excursion
                                         (goto-char end)
                                         (looking-at "[ \t]*::"))))
                                 -100)
                                ((or (looking-at "[(<=:?]")
                                     (when-let* (((eq (char-after) ?\[))
                                                 (end (viz-eglot--balanced ?\[ ?\] eol)))
                                       (save-excursion
                                         (goto-char end)
                                         (looking-at "[ \t]*("))))
                                 100)
                                (t 0)))))
                        (when (or (null best) (> score (cdr best)))
                          (setq best (cons start score)))))
                    (goto-char (1+ start))))))
      (scan from)
      (when (and (null best) (> from (pos-bol)))
        (scan (pos-bol))))
    best))

(defun viz-eglot--name-position (node)
  "Return the position of the name of NODE in the current text, or nil.
The name is on the line of the node, or for a header of several lines
on one of the next four, where only a name that a call or a definition
follows counts."
  (let ((name (viz-node-name node))
        (line (max 1 (viz-node-line node)))
        chosen)
    (when (and (not (member name '("" "<module>")))
               (viz-eglot--goto line (viz-node-col node)))
      (cl-loop
       for i from 0 to (min 4 (- (max line (viz-node-end-line node)) line))
       for found = (viz-eglot--name-on-line name (if (zerop i) (point) (pos-bol)))
       do (when (and found
                     (or (zerop i) (>= (cdr found) 100))
                     (or (null chosen) (> (cdr found) (cdr chosen))))
            (setq chosen found))
       until (or (and chosen (>= (cdr chosen) 100))
                 ;; The body starts here.
                 (progn (goto-char (pos-bol))
                        (search-forward "{" (pos-eol) t))
                 (/= 0 (forward-line 1))))
      (car chosen))))

(defun viz-eglot--position (path node column)
  "Return the LSP position of the name of NODE in the file PATH, or nil.
COLUMN is the server's function that tells the column of point."
  (viz-eglot--in-file
   path (lambda ()
          (when-let* ((at (viz-eglot--name-position node)))
            (goto-char at)
            (list :line (1- (line-number-at-pos)) :character (funcall column))))))

(defun viz-eglot--pick (items node)
  "Return the one of ITEMS, prepared by the server, that is NODE, or nil.
It has the name of NODE and starts inside it, nearest to its first line."
  (let ((first (max 1 (viz-node-line node)))
        (line (lambda (item)
                (1+ (plist-get (plist-get (or (plist-get item :selectionRange)
                                              (plist-get item :range))
                                          :start)
                               :line)))))
    (car (sort (seq-filter
                (lambda (item)
                  (and (not (memq (plist-get item :kind) '(1 2)))
                       (viz-eglot--names-p (plist-get item :name) node)
                       (<= first (funcall line item)
                           (max first (viz-node-end-line node)))))
                items)
               :key (lambda (item) (abs (- (funcall line item) first)))))))

(defun viz-eglot--buffer (index path)
  "Return a buffer whose language server can tell the calls in PATH, or nil.
That is the buffer of PATH, or else a buffer of another file of the
project of INDEX with the same extension.  A buffer of PATH with unsaved
edits gives nil: its lines are not those of the scan."
  (let ((visiting (find-buffer-visiting path))
        (root (abbreviate-file-name (file-name-as-directory (viz-index-root index))))
        (capable (lambda (buffer)
                   (with-current-buffer buffer
                     (and (eglot-managed-p)
                          (eglot-current-server)
                          (eglot-server-capable :callHierarchyProvider))))))
    (cond ((and visiting (buffer-modified-p visiting)) nil)
          ((and visiting (funcall capable visiting)) visiting)
          (t (seq-find
              (lambda (buffer)
                (let ((file (buffer-local-value 'buffer-file-truename buffer)))
                  (and file
                       (string-prefix-p root file)
                       (string-equal-ignore-case (or (file-name-extension file) "")
                                                 (or (file-name-extension path) ""))
                       (funcall capable buffer))))
              (buffer-list))))))

;;; Nodes of the server's items

(defun viz-eglot--add (index node)
  "Return the node of INDEX with the id of NODE, which is added if new.
It joins no file, so it never becomes a root of its own."
  (let ((nodes (viz-index-nodes index)))
    (or (gethash (viz-node-id node) nodes)
        (puthash (viz-node-id node) node nodes))))

(defun viz-eglot--owner (qname)
  "Return the name of the class or module that QNAME is a direct member of."
  (when (or (string-match "\\`\\(.*\\)::[^:]+\\'" qname)
            (string-match "\\`\\(.*\\)\\.[^.]+\\'" qname))
    (let ((owner (match-string 1 qname)))
      (and (not (equal owner "")) (viz-eglot--leaf owner)))))

(defun viz-eglot--python-class-end (path line)
  "Return the last line of the body of the Python class at LINE of PATH.
Some servers give a class only the range of its name."
  (or (viz-eglot--in-file
       path
       (lambda ()
         (forward-line (1- line))
         (let ((indent (lambda ()
                         (skip-chars-forward " \t" (pos-eol))
                         (current-column)))
               (header (not (search-forward ":" (pos-eol) t)))
               (last line)
               base)
           (goto-char (pos-bol))
           (setq base (funcall indent))
           (cl-loop for at from (1+ line) to (+ line 400)
                    while (zerop (forward-line 1))
                    until (eobp)
                    for width = (funcall indent)
                    unless (or (eolp) (eq (char-after) ?#))
                    do (cond (header (setq header (not (search-forward ":" (pos-eol) t))))
                             ((<= width base) (cl-return)))
                    (setq last at))
           last)))
      line))

(defun viz-eglot--node (index item mode move)
  "Return the node of INDEX that ITEM of a call hierarchy stands for, or nil.
MODE is the direction of the calls and MOVE the server's function that
goes to a column.  A function that the scan missed gets a new node, and
so does one outside of the project, as an external node."
  (let* ((uri (plist-get item :uri))
         (path (eglot-uri-to-path uri))
         (root (viz-index-root index))
         (file (viz-cli-relative root path))
         (selection (or (plist-get item :selectionRange) (plist-get item :range)))
         (range (or (plist-get item :range) selection))
         (line (1+ (plist-get (plist-get selection :start) :line)))
         (end (1+ (plist-get (plist-get range :end) :line)))
         (kind (plist-get item :kind))
         (raw (if (member (plist-get item :name) '(nil "")) "anonymous"
                (plist-get item :name)))
         (display (let ((name (viz-eglot--normalize raw)))
                    (if (equal name "") raw name)))
         (leaf (viz-eglot--leaf display)))
    (if (not file)
        ;; Outside the project.  The file tells `String::new' from `Vec::new'.
        (let* ((detail (plist-get item :detail))
               (stem (file-name-base path))
               (qualifier
                (cond ((and (stringp detail) (string-match-p "\\`[[:alnum:]_:.]+\\'" detail))
                       detail)
                      ((member stem '("mod" "index" "__init__" "lib"))
                       (let ((parent (file-name-nondirectory
                                      (directory-file-name (file-name-directory path)))))
                         (if (equal parent "") stem parent)))
                      (t stem)))
               (qname (if (and qualifier (not (equal qualifier ""))
                               (not (string-match-p "::\\|\\." display)))
                          (concat qualifier "::" display)
                        display)))
          (viz-eglot--add
           index (viz-node-create
                  :id (format "lsp_ext::%s::%s:%d" uri display line)
                  :name leaf :qname qname :kind "external" :line 0 :end-line 0
                  :col 0 :signature qname :external t)))
      (let* ((absolute (expand-file-name file root))
             (visiting (find-buffer-visiting absolute))
             (nodes (gethash file (viz-index-by-file index))))
        ;; The lines of a buffer with unsaved edits are not those of the scan.
        (unless (and visiting (buffer-modified-p visiting))
          (let ((col (viz-eglot--col absolute (plist-get selection :start) move)))
            (cond
             ;; A file, a module, the top-level code that tsserver names after
             ;; the file, or that of C#: the `<module>' node of the file.
             ((or (memq kind '(1 2))
                  (and (= line 1) (= col 1) (equal raw (file-name-nondirectory file)))
                  (string-search "<top-level-statements-entry-point>" raw))
              (or (cl-find "<module>" nodes :key #'viz-node-name :test #'equal)
                  (viz-eglot--add
                   index (viz-node-create
                          :id (concat file "::<module>:1") :name "<module>"
                          :qname (concat file "::<module>") :kind "function"
                          :file file :line 1 :end-line (max 1 end) :col 1
                          :signature (format "<module %s>" file)))))
             ;; The smallest node of that name around the line.
             ((car (sort (seq-filter
                          (lambda (node)
                            (and (<= (viz-node-line node) line (viz-node-end-line node))
                                 (not (equal (viz-node-name node) "<module>"))
                                 (viz-eglot--names-p raw node)))
                          nodes)
                         :key (lambda (node)
                                (list (- (viz-node-end-line node) (viz-node-line node))
                                      (abs (- (viz-node-line node) line))
                                      (abs (- (viz-node-col node) col)))))))
             ;; `new Svc()' leads to a class: show its constructor, once.
             ((and (eq mode 'outgoing) (memq kind '(5 23))
                   (let* ((first (1+ (plist-get (plist-get range :start) :line)))
                          (last (if (and (<= end first)
                                         (equal (plist-get item :range)
                                                (plist-get item :selectionRange)))
                                    (viz-eglot--python-class-end absolute line)
                                  end)))
                     (car (sort (seq-filter
                                 (lambda (node)
                                   (and (equal (viz-node-kind node) "method")
                                        (<= first (viz-node-line node) last)
                                        (equal (viz-eglot--owner (viz-node-qname node)) leaf)
                                        (member (viz-node-name node)
                                                (list "constructor" "__init__" leaf))))
                                 nodes)
                                :key (lambda (node)
                                       (abs (- (viz-node-line node) line))))))))
             ;; C# servers also list fields and properties: only a method, a
             ;; constructor, a function or an operator counts there.
             ((and (string-suffix-p ".cs" file) (not (memq kind '(6 9 12 25))))
              nil)
             (t (viz-eglot--add
                 index (viz-node-create
                        :id (format "lsp::%s::%s:%d" file display line)
                        :name leaf :qname display
                        :kind (if (memq kind '(6 9)) "method" "function")
                        :file file :line line :end-line (max line end) :col col
                        :signature display))))))))))

;;; Merge

(defun viz-eglot--skip-part (limit)
  "Move over one part of a call at point, up to LIMIT.
A part is a name, a `::', type arguments in angle brackets, an argument
list or an initializer in braces.  Return non-nil when point moved."
  (let ((from (point)))
    (cond
     ((> (skip-chars-forward (concat viz-eglot--ident "~#") limit) 0))
     ((and (looking-at "::") (<= (+ (point) 2) limit))
      (forward-char 2))
     ((eq (char-after) ?<)
      (when-let* ((to (viz-eglot--balanced ?< ?> limit)))
        (goto-char to)))
     (t
      (skip-chars-forward " \t\n" limit)
      (goto-char (or (pcase (char-after)
                       (?\( (viz-eglot--balanced ?\( ?\) limit))
                       (?{ (viz-eglot--balanced ?{ ?} limit)))
                     from))))
    (> (point) from)))

(defun viz-eglot--covered-p (edge end move)
  "Return non-nil when a call of the server that ends at END is that of EDGE.
END is an LSP position.  It is the same call when it ends where the name
that EDGE points at ends, or the arguments or the initializer after that
name.  Point is at the start of the text of the file, and MOVE goes to a
column of the server's positions."
  (let ((limit (save-excursion
                 (forward-line (plist-get end :line))
                 (funcall move (plist-get end :character))
                 (point)))
        (moved t)
        covered)
    (when-let* ((start (viz-eglot--goto (viz-edge-line edge) (viz-edge-col edge))))
      (while (and moved (not covered))
        (setq covered (and (= (point) limit) (> (point) start))
              moved (and (< (point) limit) (viz-eglot--skip-part limit))))
      covered)))

(defun viz-eglot--merge (index node mode calls move)
  "Return the edges of NODE in INDEX with the CALLS of the server merged in.
MODE is the direction of CALLS and MOVE the server's function that goes
to a column.  A call of the server replaces the scan's edge to the same
function, and the best guess of the scan at the same call site.  Return
nil when CALLS has nothing to add."
  (viz-eglot--with-files
    (let* ((root (viz-index-root index))
           (incoming (eq mode 'incoming))
           (seen (make-hash-table :test 'equal))
           (targets (make-hash-table :test 'eq))
           (by-file (viz-index-by-file index))
           edges covered)
      (dolist (call calls)
        ;; An item of a shape that the protocol does not have is left out.  So
        ;; is an outgoing call without a call site, before it gets a node:
        ;; clangd answers for every function of the same name (a second
        ;; `main'), and the call sites of the others are in other files.
        (ignore-errors
          (when-let* (((or incoming
                           (not (seq-empty-p (plist-get call :fromRanges)))))
                      (target (viz-eglot--node
                               index (plist-get call (if incoming :from :to)) mode move)))
            (let* ((caller (if incoming target node))
                   (callee (if incoming node target))
                   (file (viz-node-file caller))
                   (path (and file (expand-file-name file root)))
                   (all (append (plist-get call :fromRanges) nil))
                   (ranges all))
              ;; C# servers list the calls of a local function under its
              ;; method too: keep those on lines of the caller itself.
              (when (and ranges (not incoming) file (string-suffix-p ".cs" file))
                (setq ranges
                      (seq-filter
                       (lambda (range)
                         (let ((line (1+ (plist-get (plist-get range :start) :line)))
                               (span (- (viz-node-end-line caller) (viz-node-line caller))))
                           (and (<= (viz-node-line caller) line (viz-node-end-line caller))
                                (not (seq-some
                                      (lambda (inner)
                                        (and (<= (viz-node-line inner) line
                                                 (viz-node-end-line inner))
                                             (< (- (viz-node-end-line inner)
                                                   (viz-node-line inner))
                                                span)))
                                      (gethash file by-file))))))
                       ranges)))
              ;; Each site is (LINE COL LAST-LINE END).  A range of a wrong
              ;; shape fails here, before anything is recorded.
              (let ((sites (mapcar
                            (lambda (range)
                              (let ((start (plist-get range :start))
                                    (end (plist-get range :end)))
                                (list (1+ (plist-get start :line))
                                      (viz-eglot--col path start move)
                                      (1+ (plist-get end :line))
                                      (and (natnump (plist-get end :character))
                                           end))))
                            ranges)))
                (when (or ranges (null all))
                  (puthash target t targets)
                  (when file
                    (setf (alist-get file covered nil nil #'equal)
                          (append sites (alist-get file covered nil nil #'equal))))
                  (dolist (site (or sites (list (list (viz-node-line caller) 1))))
                    (let ((key (list (viz-node-id caller) (viz-node-id callee)
                                     (car site) (cadr site))))
                      (unless (gethash key seen)
                        (puthash key t seen)
                        (push (viz-edge-create :caller caller :callee callee
                                               :line (car site) :col (cadr site)
                                               :confidence 'exact :lsp t)
                              edges))))))))))
      (when edges
        ;; The edges of the scan that the server did not replace stay.
        (dolist (edge (viz-cli-edges index node mode))
          (let* ((target (if incoming (viz-edge-caller edge) (viz-edge-callee edge)))
                 (file (viz-node-file (viz-edge-caller edge))))
            (unless (or (gethash target targets)
                        (and (or (eq (viz-edge-confidence edge) 'heuristic)
                                 (viz-node-external target))
                             (seq-some
                              (pcase-lambda (`(,first ,_col ,last ,end))
                                (and end (<= first (viz-edge-line edge) last)
                                     (viz-eglot--in-file
                                      (expand-file-name file root)
                                      (lambda ()
                                        (viz-eglot--covered-p edge end move)))))
                              (alist-get file covered nil nil #'equal))))
              (push edge edges))))
        (viz-cli-sort-edges edges mode)))))

;;; Requests

(defun viz-eglot-calls (index node mode callback)
  "Ask the language server for the calls of NODE in INDEX, without blocking.
MODE is `outgoing' or `incoming'.  CALLBACK is called later with the
edges of NODE with the server's calls merged in, or with nil when there
is no server for its file, no answer in `viz-lsp-timeout' seconds, or
nothing to add."
  (let* ((path (and (viz-node-file node)
                    (expand-file-name (viz-node-file node) (viz-index-root index))))
         (buffer (and path (viz-eglot--buffer index path)))
         (server (and buffer (with-current-buffer buffer (eglot-current-server))))
         (move (and buffer (buffer-local-value 'eglot-move-to-linepos-function buffer)))
         (column (and buffer (buffer-local-value 'eglot-current-linepos-function buffer)))
         (position (and buffer
                        (viz-eglot--with-files
                          (viz-eglot--position path node column)))))
    (cl-labels
        ((answer (edges)
           (run-with-timer 0 nil callback edges))
         (request (method params then)
           (condition-case nil
               (jsonrpc-async-request server method params
                                      :timeout viz-lsp-timeout
                                      :success-fn then
                                      :error-fn (lambda (_error) (answer nil))
                                      :timeout-fn (lambda () (answer nil)))
             (error (answer nil)))))
      (if (not position)
          (answer nil)
        (request
         :textDocument/prepareCallHierarchy
         (list :textDocument (list :uri (eglot-path-to-uri path)) :position position)
         (lambda (items)
           (if-let* ((item (ignore-errors
                             (viz-eglot--pick (append items nil) node))))
               (request
                (if (eq mode 'incoming)
                    :callHierarchy/incomingCalls
                  :callHierarchy/outgoingCalls)
                (list :item item)
                (lambda (calls)
                  (answer (ignore-errors
                            (viz-eglot--merge index node mode (append calls nil) move)))))
             (answer nil))))))))

(provide 'viz-eglot)
;;; viz-eglot.el ends here
