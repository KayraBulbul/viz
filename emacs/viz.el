;;; viz.el --- Call graph of a project as an interactive tree  -*- lexical-binding: t; -*-

;; Copyright (c) 2026 Kayra Bulbul
;; SPDX-License-Identifier: MIT

;; Author: Kayra Bulbul
;; URL: https://github.com/KayraBulbul/viz
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: tools

;;; Commentary:

;; Shows who calls what in a project as a tree, with the source of the
;; selected function beside it.  The graph comes from the `viz' command
;; line program, which reads the project with Tree-sitter.
;;
;; `viz' starts from the entry points of the project and `viz-cursor'
;; from the function at point.  The keys of the tree are in `viz-mode'.

;;; Code:

(require 'cl-lib)
(require 'text-property-search)
(require 'xref)
(require 'viz-cli)
(require 'viz-tree)

(defcustom viz-show-external nil
  "Whether a new tree shows external and unresolved calls."
  :type 'boolean
  :group 'viz)

(defcustom viz-tree-width 0.42
  "Share of the frame's width that the tree takes.
The preview takes the rest."
  :type 'number
  :group 'viz)

(defcustom viz-lsp t
  "Whether to ask the language server for the calls of an expanded function.
That takes eglot, with a server for the file of the function."
  :type 'boolean
  :group 'viz)

(defface viz-preview-line '((t :inherit highlight :extend t))
  "Face of the line that the preview points at."
  :group 'viz)

(defconst viz--buffer "*viz*"
  "Name of the buffer that shows the tree.")

(defconst viz--max-preview (* 2 1024 1024)
  "Size in bytes above which a file is not previewed.")

(defvar viz--scan nil
  "The scan that will open a tree, while it runs.")

(defvar-local viz--tree nil
  "The `viz-tree' that this buffer shows.")

(defvar-local viz--windows nil
  "The window configuration that this tree replaced.")

(defvar-local viz--preview nil
  "The buffer that shows the source of the row at point.")

(defvar-local viz--overlay nil
  "The overlay on the line that the preview points at.")

(defvar-local viz--shown nil
  "What the preview shows: where a row leads to and its name, or the filter.")

(defvar-local viz--file nil
  "The file whose text is in the preview.")

(defvar-local viz--line-map nil
  "The `viz-cli-line-map' of the file in the preview.")

(defvar-local viz--refreshing nil
  "Non-nil while a scan runs that will refresh this tree.")

(defvar-local viz--asked nil
  "What the language server was asked, as (OUTGOING . INCOMING).
Each is a table from a node to t once the answer is in, and before that
to (pending . PATHS) with the rows to expand when the answer has calls.")

;;; Rows in the buffer

(defun viz--row ()
  "Return the row of the line at point, or nil."
  (get-text-property (pos-bol) 'viz-row))

(defun viz--target (row)
  "Return where ROW leads to, as (FILE LINE COL CALL-SITE).
That is the definition of its function, or the call of an external one,
which makes CALL-SITE non-nil."
  (let* ((node (viz-row-node row))
         (edge (viz-row-edge row))
         (caller (and edge (viz-edge-caller edge))))
    (cond ((viz-node-file node)
           (list (viz-node-file node) (max 1 (viz-node-line node))
                 (max 1 (viz-node-col node)) nil))
          ((and caller (viz-node-file caller))
           (list (viz-node-file caller) (max 1 (viz-edge-line edge))
                 (max 1 (viz-edge-col edge)) t)))))

(defun viz--goto (line col)
  "Go to LINE and to the byte COL of it.  Both start at 1."
  (widen)
  (goto-char (point-min))
  (forward-line (1- line))
  (goto-char (min (pos-eol)
                  (or (byte-to-position (+ (position-bytes (point)) col -1))
                      (pos-eol)))))

(defun viz--header (text)
  "Return TEXT as a header line that shows it as it is."
  (string-replace "%" "%%" text))

(defun viz--insert (rows)
  "Insert the lines of ROWS at point."
  (insert (mapconcat (lambda (row)
                       (propertize (viz-tree-row-text row) 'viz-row row))
                     rows "\n")))

(declare-function viz-eglot-calls "viz-eglot")

(defun viz--call-in-tree (buffer function)
  "Call FUNCTION in the tree BUFFER, if it lives.
In its window when it has one, where point is the one the user sees."
  (when (buffer-live-p buffer)
    (if-let* ((window (get-buffer-window buffer t)))
        (with-selected-window window
          (funcall function))
      (with-current-buffer buffer
        (funcall function)))))

(defun viz--asked (row)
  "Return (TABLE . STATE): what the language server was asked about ROW.
TABLE is the one of `viz--asked' for the direction of the tree."
  (let ((table (if (eq (viz-tree-mode viz--tree) 'incoming)
                   (cdr viz--asked)
                 (car viz--asked))))
    (cons table (gethash (viz-row-node row) table))))

(defun viz--ask (row &optional expand)
  "Ask the language server for the calls of the function of ROW, once.
With EXPAND, the user wants ROW expanded: ask again after an answer that
had nothing to add, and expand ROW when the answer has calls."
  (pcase-let* ((tree viz--tree)
               (index (viz-tree-index tree))
               (mode (viz-tree-mode tree))
               (node (viz-row-node row))
               (buffer (current-buffer))
               (`(,table . ,state) (viz--asked row)))
    (when (and viz-lsp (featurep 'eglot)
               (viz-node-file node)
               (not (viz-row-cycle row))
               (not (gethash node (viz-tree-lsp tree mode))))
      (cond
       ((consp state)
        (when expand
          (push (viz-row-path row) (cdr state))))
       ((and state (not expand)))
       (t
        (require 'viz-eglot)
        (puthash node (list 'pending (and expand (viz-row-path row))) table)
        (viz-eglot-calls
         index node mode
         (lambda (edges)
           (viz--call-in-tree
            buffer
            (lambda ()
              ;; A refresh in between made this an answer about an old scan.
              (when (eq index (viz-tree-index viz--tree))
                (let ((paths (cdr (gethash node table))))
                  (puthash node t table)
                  (when edges
                    (puthash node edges (viz-tree-lsp tree mode))
                    (when (eq mode (viz-tree-mode tree))
                      (dolist (path (delq nil paths))
                        (puthash path t (viz-tree-expanded tree))))
                    ;; New calls can change the rows anywhere.
                    (viz--render)))))))))))))

(defun viz--ask-rows (rows)
  "Ask the language server about those of ROWS that the user expanded.
That includes a row that shows no calls now: its calls may have come
from the server before a refresh."
  (dolist (row rows)
    (when (gethash (viz-row-path row) (viz-tree-expanded viz--tree))
      (viz--ask row))))

(defun viz--update ()
  "Show the state of the tree in the header line, and the row at point."
  (let ((tree viz--tree))
    (setq header-line-format
          (viz--header
           (format " viz [%s]%s%s%s (%d)"
                   (if (eq (viz-tree-mode tree) 'incoming) "Incoming" "Outgoing")
                   (if viz--refreshing " [refreshing...]" "")
                   (if (viz-tree-show-external tree) " [ext]" "")
                   (if (equal (viz-tree-filter tree) "") ""
                     (format " [/%s]" (viz-tree-filter tree)))
                   (if (get-text-property (point-min) 'viz-row)
                       (count-lines (point-min) (point-max))
                     0)))))
  (viz--preview-row))

(defun viz--render (&optional where)
  "Draw every row of the tree again.
Go to the row whose path is WHERE, by default that of the row at point,
or else stay on the line.  When WHERE is t, go to the first row."
  (let ((line (line-number-at-pos))
        (path (cond ((eq where t) nil)
                    (where)
                    ((viz--row) (viz-row-path (viz--row)))))
        (filter (viz-tree-filter viz--tree))
        (rows (viz-tree-rows viz--tree)))
    (with-silent-modifications
      (erase-buffer)
      (cond (rows (viz--insert rows))
            ((equal filter "") (insert "  (empty call graph)"))
            (t (insert (format "  (no matches for '%s', press C-l to clear)"
                               filter)))))
    (goto-char (point-min))
    (unless (eq where t)
      (if-let* ((match (and path (text-property-search-forward
                                  'viz-row path
                                  (lambda (path row)
                                    (and row (equal path (viz-row-path row))))))))
          (goto-char (prop-match-beginning match))
        (forward-line (1- line))
        (goto-char (pos-bol))))
    (viz--update)
    (viz--ask-rows rows)))

(defun viz--redraw-row ()
  "Draw the row at point and the rows below it again."
  (let* ((row (viz--row))
         (rows (viz-tree-rows viz--tree row))
         (start (pos-bol))
         (end (pos-eol)))
    (while (and (< end (point-max))
                (> (viz-row-depth (get-text-property (1+ end) 'viz-row))
                   (viz-row-depth row)))
      (goto-char (1+ end))
      (setq end (pos-eol)))
    (with-silent-modifications
      (delete-region start end)
      (goto-char start)
      (viz--insert rows))
    (goto-char start)
    (viz--update)
    (viz--ask-rows rows)))

;;; Preview

(define-minor-mode viz-preview-mode
  "Minor mode of the buffer that shows the source of a row of the tree."
  :interactive nil
  :keymap (define-keymap "q" #'viz-quit "<escape>" #'viz-quit)
  (setq buffer-read-only t
        truncate-lines t
        display-line-numbers t))

(defun viz--preview-text (title &rest lines)
  "Show LINES in the preview under TITLE, in place of a file."
  (delete-overlay viz--overlay)
  (setq viz--file nil)
  (with-current-buffer viz--preview
    (fundamental-mode)
    (with-silent-modifications
      (erase-buffer)
      (insert (string-join lines "\n")))
    (viz-preview-mode)
    (setq display-line-numbers nil
          header-line-format (viz--header (concat " " title)))))

(defun viz--preview-file (file line suffix)
  "Show LINE of FILE of the project in the preview.
SUFFIX is added to the header line."
  (let* ((path (expand-file-name file (viz-index-root (viz-tree-index viz--tree))))
         (overlay viz--overlay)
         (window (get-buffer-window viz--preview t))
         (load (not (equal path viz--file)))
         ;; Unsaved text is what the user will see after a jump.
         (visiting (find-buffer-visiting path))
         (unsaved (and visiting (buffer-modified-p visiting) visiting))
         (size (if unsaved
                   (buffer-size unsaved)
                 (file-attribute-size (file-attributes (file-truename path))))))
    (cond
     ((not (or unsaved (file-regular-p path)))
      (viz--preview-text file (format "File not found: %s" path)))
     ((> size viz--max-preview)
      (viz--preview-text file (format "File too large to preview (%d bytes)" size)))
     (t
      (when load
        (setq viz--file path
              viz--line-map (viz-cli-line-map unsaved)))
      (setq line (car (funcall viz--line-map line t)))
      (with-current-buffer viz--preview
        (when load
          (with-silent-modifications
            (erase-buffer)
            (if unsaved
                (insert (with-current-buffer unsaved
                          (save-restriction
                            (widen)
                            (buffer-substring-no-properties (point-min) (point-max)))))
              (insert-file-contents path)))
          ;; The mode colors the text.  Its hooks stay out: they start
          ;; language servers and checkers.
          (with-demoted-errors "viz: %S"
            (let ((buffer-file-name path)
                  (inhibit-message t))
              (delay-mode-hooks
                (fundamental-mode)
                (set-auto-mode))))
          (font-lock-mode 1)
          (viz-preview-mode))
        (viz--goto line 1)
        (move-overlay overlay (pos-bol) (pos-bol 2) (current-buffer))
        (setq header-line-format
              (viz--header (format " %s:%d%s" file (line-number-at-pos) suffix)))
        (when window
          (set-window-point window (point))
          (with-selected-window window
            (recenter))))))))

(defun viz--preview-row ()
  "Show the source that the row at point leads to in the preview."
  (let* ((row (viz--row))
         ;; A redraw makes new rows for the same place: the preview stays.
         (shows (if row
                    (list 'row (viz--target row) (viz-node-qname (viz-row-node row)))
                  (list 'none (viz-tree-filter viz--tree)))))
    (unless (or (equal viz--shown shows)
                (not (buffer-live-p viz--preview)))
      (setq viz--shown shows)
      (condition-case err
          (pcase (and row (viz--target row))
            (`(,file ,line ,_ ,call-site)
             (viz--preview-file
              file line
              (if call-site
                  (format " (call site -> %s)" (viz-node-qname (viz-row-node row)))
                "")))
            ((guard row)
             (viz--preview-text
              "External"
              (format "External symbol: %s" (viz-node-qname (viz-row-node row)))
              "" "No local source file is associated with this symbol."))
            ((guard (equal (viz-tree-filter viz--tree) ""))
             (viz--preview-text "Preview" "No symbols in call graph."))
            (_ (viz--preview-text
                "Preview"
                (format "No symbols match filter: %s" (viz-tree-filter viz--tree)))))
        ;; An error here would take this function off `post-command-hook'.
        (error (viz--preview-text "Preview" (error-message-string err)))))))

;;; Commands in the tree

(defun viz--forget (row)
  "Forget that an answer of the language server was to expand ROW."
  (pcase-let ((`(,_table . ,state) (viz--asked row)))
    (when (consp state)
      (setcdr state (delete (viz-row-path row) (cdr state))))))

(defun viz-toggle ()
  "Expand or collapse the function at point."
  (interactive nil viz-mode)
  (when-let* ((row (viz--row)))
    (if (viz-row-expanded row)
        (viz--forget row)
      ;; A language server may know calls where the scan found none.
      (viz--ask row t))
    (when (viz-tree-set-expanded viz--tree row (not (viz-row-expanded row)))
      (viz--redraw-row))))

(defun viz-collapse ()
  "Collapse the function at point, or go to the one above it in the tree."
  (interactive nil viz-mode)
  (when-let* ((row (viz--row)))
    (viz--forget row)
    (if (viz-tree-set-expanded viz--tree row nil)
        (viz--redraw-row)
      (when (> (viz-row-depth row) 0)
        (while (>= (viz-row-depth (progn (forward-line -1) (viz--row)))
                   (viz-row-depth row)))))))

(defun viz--set-mode (mode)
  "Show the calls of the tree in the direction MODE."
  (when (viz-tree-set-mode viz--tree mode)
    ;; Every row is collapsed now, so no answer is to expand one.
    (dolist (table (list (car viz--asked) (cdr viz--asked)))
      (maphash (lambda (_node state)
                 (when (consp state)
                   (setcdr state nil)))
               table))
    (viz--render t)))

(defun viz-outgoing ()
  "Show the calls that each function makes."
  (interactive nil viz-mode)
  (viz--set-mode 'outgoing))

(defun viz-incoming ()
  "Show the callers of each function."
  (interactive nil viz-mode)
  (viz--set-mode 'incoming))

(defun viz-toggle-external ()
  "Show or hide the external and unresolved calls."
  (interactive nil viz-mode)
  (setf (viz-tree-show-external viz--tree) (not (viz-tree-show-external viz--tree)))
  (viz--render))

(defun viz-filter (filter)
  "Show only the functions whose name or file contains FILTER."
  (interactive (list (read-string "Viz filter: " (viz-tree-filter viz--tree)))
               viz-mode)
  (when (viz-tree-set-filter viz--tree filter)
    (viz--render t)))

(defun viz-clear-filter ()
  "Show every function again."
  (interactive nil viz-mode)
  (viz-filter ""))

(defun viz-jump ()
  "Close the tree and go to the function at point.
For an external function, go to the call of it."
  (interactive nil viz-mode)
  (when-let* ((row (viz--row)))
    (pcase (viz--target row)
      ('nil (message "viz: external symbol has no local source file"))
      (`(,file ,line ,col . ,_)
       (let ((path (expand-file-name file (viz-index-root (viz-tree-index viz--tree)))))
         (if (not (file-regular-p path))
             (message "viz: file no longer exists: %s" file)
           (viz-quit)
           ;; Where the user was, for `xref-go-back'.
           (set-buffer (window-buffer))
           (xref-push-marker-stack)
           (find-file path)
           (viz--goto (car (funcall (viz-cli-line-map (current-buffer)) line t)) col)
           (recenter)))))))

(defun viz-quit ()
  "Close the tree and put the windows back as they were."
  (interactive)
  (when-let* ((buffer (get-buffer viz--buffer)))
    (kill-buffer buffer)))

(defun viz--close ()
  "Put back the windows that the tree of this buffer replaced."
  (let* ((windows viz--windows)
         (preview viz--preview)
         (frame (and windows (window-configuration-frame windows))))
    (when (and (frame-live-p frame)
               (or (get-buffer-window (current-buffer) frame)
                   (and (buffer-live-p preview) (get-buffer-window preview frame))))
      (set-window-configuration windows t))
    (when (buffer-live-p preview)
      (kill-buffer preview))))

(defvar-keymap viz-mode-map
  :doc "Keymap of `viz-mode'."
  :suppress t
  "l" #'viz-toggle
  "TAB" #'viz-toggle
  "z o" #'viz-toggle
  "h" #'viz-collapse
  "z c" #'viz-collapse
  "RET" #'viz-jump
  "o" #'viz-outgoing
  "i" #'viz-incoming
  "e" #'viz-toggle-external
  "/" #'viz-filter
  "C-l" #'viz-clear-filter
  "r" #'viz-refresh
  "q" #'viz-quit
  "<escape>" #'viz-quit
  "j" #'next-line
  "k" #'previous-line)

(define-derived-mode viz-mode nil "viz"
  "Major mode of the call tree of viz.

A row shows a function.  `▸' and `▾' mark one that can be expanded and
one that is, `×3' three call sites, `~' a best guess, `[ext]' an
external or unresolved function and `↺' one that is already above in
its branch.

\\{viz-mode-map}"
  :interactive nil
  (setq buffer-read-only t
        truncate-lines t
        mode-line-format
        '(:eval (if (< (window-total-width) 78)
                    " l/h:fold RET:jump o/i e / r q"
                  " l:expand  h:collapse  RET:jump  o/i:dir  e:ext  /:filter  \
r:refresh  q:quit")))
  (buffer-disable-undo)
  (hl-line-mode)
  (add-hook 'post-command-hook #'viz--preview-row nil t)
  (add-hook 'kill-buffer-hook #'viz--close nil t))

(put 'viz-mode 'mode-class 'special)

;; The keys above are those of the Neovim plugin, so in evil they go
;; before the keys of its states.
(declare-function evil-set-initial-state "ext:evil-core")
(declare-function evil-make-overriding-map "ext:evil-core")
(declare-function evil-normalize-keymaps "ext:evil-core")
(with-eval-after-load 'evil
  (evil-set-initial-state 'viz-mode 'normal)
  (evil-make-overriding-map viz-mode-map)
  (evil-make-overriding-map viz-preview-mode-map)
  (add-hook 'viz-preview-mode-hook #'evil-normalize-keymaps))

;;; Opening a tree

(defun viz--show (index roots)
  "Show the tree of INDEX in place of the windows of the frame.
ROOTS are the nodes to start from, or nil for the entry points."
  (viz-quit)
  (let* ((windows (current-window-configuration))
         (buffer (get-buffer-create viz--buffer))
         (preview (get-buffer-create "*viz-preview*"))
         ;; Take the frame from a window that is not at a side of it.  What
         ;; this changes about the window comes back with WINDOWS.
         (ignore-window-parameters t)
         (window (seq-find (lambda (window)
                             (not (window-parameter window 'window-side)))
                           (window-list nil 'no-minibuffer)))
         (width (progn
                  (delete-other-windows window)
                  (set-window-dedicated-p window nil)
                  (set-window-buffer window buffer)
                  (window-total-width window))))
    (set-window-buffer
     (split-window window
                   (max window-min-width
                        (min (- width window-min-width)
                             (round (* viz-tree-width width))))
                   'right)
     preview)
    (select-window window)
    (viz-mode)
    (setq viz--tree (viz-tree-create index :roots roots
                                     :show-external viz-show-external)
          viz--windows windows
          viz--asked (cons (make-hash-table :test 'eq) (make-hash-table :test 'eq))
          viz--preview preview
          viz--overlay (make-overlay 1 1 preview)
          default-directory (file-name-as-directory (viz-index-root index)))
    (overlay-put viz--overlay 'face 'viz-preview-line)
    (viz--render t)))

(defun viz--cancel ()
  "Stop the scan that runs, also in the tree that it was to refresh."
  (when viz--scan
    (viz-cli-cancel viz--scan)
    (setq viz--scan nil)
    (when-let* ((buffer (get-buffer viz--buffer)))
      (with-current-buffer buffer
        (when viz--refreshing
          (setq viz--refreshing nil)
          (viz--update))))))

(defun viz--open (root at-point)
  "Scan the project at ROOT, by default that of this buffer, and show it.
Start from the function at point when AT-POINT is non-nil."
  (let ((file (buffer-file-name))
        (line (line-number-at-pos nil t))
        (col (save-restriction
               (widen)
               (1+ (- (position-bytes (point)) (position-bytes (pos-bol))))))
        (root (or root (viz-cli-root)))
        notes scan)
    (when at-point
      ;; The scan reads the saved file.
      (pcase-let ((`(,saved . ,exact)
                   (funcall (viz-cli-line-map (current-buffer)) line)))
        (setq line saved)
        (unless exact
          (push "viz: point is on unsaved changes; using the nearest saved line"
                notes))))
    (viz--cancel)
    (message "viz: scanning %s..." (abbreviate-file-name root))
    (cl-labels
        ((show (index node)
           (cond ((not (eq viz--scan scan))) ; a later command took over
                 ;; Not while the user types in the minibuffer.
                 ((active-minibuffer-window)
                  (run-with-timer 0.2 nil #'show index node))
                 (t
                  (setq viz--scan nil)
                  (viz--show index (and node (list node)))
                  (message (and notes "%s") (string-join (reverse notes) "\n"))))))
      (setq scan (viz-cli-scan
                  root
                  (lambda (err index)
                    (if err
                        (progn (setq viz--scan nil)
                               (message "viz: %s" err))
                      (let ((node (and at-point file
                                       (viz-cli-node-at index file line col))))
                        (when (and at-point (not node))
                          (push "viz: no function at point; showing the entry points"
                                notes))
                        (show index node)))))
            viz--scan scan))))

;;;###autoload
(defun viz (&optional root)
  "Show the call tree of this buffer's project, from its entry points.
With a prefix argument, ask for the directory ROOT to scan."
  (interactive (list (and current-prefix-arg
                          (read-directory-name "Project to scan: "))))
  (viz--open root nil))

;;;###autoload
(defun viz-cursor ()
  "Show the call tree of the function at point."
  (interactive)
  (viz--open nil t))

;;;###autoload
(defun viz-refresh ()
  "Scan the project again and show what changed in the tree.
The scan reuses what it saved for the files that did not change.
Expanded rows stay expanded.  Without a tree, open one."
  (interactive)
  (if-let* ((buffer (get-buffer viz--buffer)))
      (with-current-buffer buffer
        (viz--cancel)
        (setq viz--scan
              (viz-cli-scan
               (viz-index-root (viz-tree-index viz--tree))
               (lambda (err index)
                 (setq viz--scan nil)
                 (viz--call-in-tree buffer (lambda () (viz--refreshed err index))))))
        (setq viz--refreshing t)
        (viz--update))
    (viz)))

(defun viz--refreshed (err index)
  "Show INDEX, a newer scan, in this tree, or report that it failed with ERR."
  (setq viz--refreshing nil)
  (if err
      (progn (viz--update)
             (message "viz: %s" err))
    (let ((roots (viz-tree-roots viz--tree))
          (path (viz-tree-update viz--tree index
                                 (and (viz--row) (viz-row-path (viz--row))))))
      ;; The files may have changed too, and the language server is asked
      ;; again about the new scan.
      (setq viz--file nil
            viz--shown nil)
      (clrhash (car viz--asked))
      (clrhash (cdr viz--asked))
      (viz--render path)
      (when (and roots (not (viz-tree-roots viz--tree)))
        (message "viz: the function of this tree is gone; showing the entry points")))))

(provide 'viz)
;;; viz.el ends here
