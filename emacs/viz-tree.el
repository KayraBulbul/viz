;;; viz-tree.el --- The call tree that viz shows  -*- lexical-binding: t; -*-

;; Copyright (c) 2026 Kayra Bulbul
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Turns an index into the rows of a call tree: which functions are the
;; roots, which calls show below an expanded row, and the text of each
;; row.  Nothing here touches a window.

;;; Code:

(require 'cl-lib)
(require 'viz-cli)

(defface viz-glyph '((t :inherit font-lock-keyword-face))
  "Face of the marker of a row that can be expanded."
  :group 'viz)
(defface viz-node-name '((t :inherit font-lock-function-name-face))
  "Face of a function name."
  :group 'viz)
(defface viz-external '((t :inherit font-lock-comment-face))
  "Face of an external or unresolved function."
  :group 'viz)
(defface viz-cycle '((t :inherit warning))
  "Face of a row that repeats one of its ancestors."
  :group 'viz)
(defface viz-location '((t :inherit shadow))
  "Face of the file and line of a function."
  :group 'viz)
(defface viz-heuristic '((t :inherit font-lock-doc-face))
  "Face of the marker of a call that is a best guess."
  :group 'viz)
(defface viz-lsp-tag '((t :inherit font-lock-builtin-face))
  "Face of the tag of a call that the language server reported."
  :group 'viz)
(defface viz-count '((t :inherit font-lock-constant-face))
  "Face of the number of call sites."
  :group 'viz)

(defconst viz-tree--max-depth 64
  "Rows this deep cannot be expanded.")

(cl-defstruct (viz-tree (:constructor viz-tree--create) (:copier nil))
  "What the tree of INDEX shows.
MODE is `outgoing' or `incoming'.  ROOTS are the nodes the tree was
opened at, or nil for the entry points of the project.  EXPANDED holds
the paths of the expanded rows.  LSP-OUT and LSP-IN map a node to its
edges with the calls of a language server merged in."
  index (mode 'outgoing) show-external (filter "") roots
  (expanded (make-hash-table :test 'equal))
  (lsp-out (make-hash-table :test 'eq))
  (lsp-in (make-hash-table :test 'eq)))

(cl-defstruct (viz-row (:constructor viz-row--create) (:copier nil))
  "A line of the tree: NODE, reached from the row PARENT over EDGE.
COUNT is the number of such calls.  PATH lists the ids of NODE and of
its ancestors, nearest first."
  node edge count parent depth path cycle expandable expanded)

(defun viz-tree--one-line (text)
  "Return TEXT with its line breaks turned into spaces."
  (if (string-match-p "[\r\n]" text)
      (replace-regexp-in-string "[\r\n]+" " " text)
    text))

(defun viz-tree--target (tree edge)
  "Return the node that EDGE leads to in TREE, or nil when it is hidden."
  (let ((node (if (eq (viz-tree-mode tree) 'incoming)
                  (viz-edge-caller edge)
                (viz-edge-callee edge))))
    (and (or (viz-tree-show-external tree) (not (viz-node-external node)))
         node)))

(defun viz-tree-lsp (tree mode)
  "Return the table of TREE with the edges of a language server for MODE."
  (if (eq mode 'incoming) (viz-tree-lsp-in tree) (viz-tree-lsp-out tree)))

(defun viz-tree--edges (tree node &optional unsorted)
  "Return the calls of NODE in the direction of TREE, sorted unless UNSORTED.
Those of a language server come in place of the scan's."
  (or (gethash node (viz-tree-lsp tree (viz-tree-mode tree)))
      (viz-cli-edges (viz-tree-index tree) node (viz-tree-mode tree) unsorted)))

(defun viz-tree--edge-rank (edge)
  "Return a list that sorts EDGE before the edges that say less about a call.
A call from the language server comes first, then the more certain one,
then the earlier call site."
  (list (- (+ (if (viz-edge-lsp edge) 10 0)
              (pcase (viz-edge-confidence edge)
                ('exact 3) ('heuristic 2) ('external 1) (_ 0))))
        (viz-edge-line edge) (viz-edge-col edge)))

(defun viz-tree-children (tree node)
  "Return the calls that TREE shows below NODE, as (TARGET EDGE COUNT).
Each target comes once, with the number of its calls and the best edge."
  (let ((seen (make-hash-table :test 'eq))
        children)
    (dolist (edge (viz-tree--edges tree node))
      (when-let* ((target (viz-tree--target tree edge)))
        (if-let* ((child (gethash target seen)))
            (progn
              (cl-incf (nth 2 child))
              (when (value< (viz-tree--edge-rank edge)
                            (viz-tree--edge-rank (nth 1 child)))
                (setf (nth 1 child) edge)))
          (push (puthash target (list target edge 1) seen) children))))
    (nreverse children)))

;;; Roots

(defun viz-tree--matcher (filter)
  "Return a function that tells whether a node matches FILTER.
A node matches when its name, qualified name or file contains FILTER,
whatever the case."
  (let ((regexp (regexp-quote filter)))
    (lambda (node)
      (let ((case-fold-search t))
        (or (string-match-p regexp (viz-node-name node))
            (string-match-p regexp (viz-node-qname node))
            (and (viz-node-file node)
                 (string-match-p regexp (viz-node-file node))))))))

(defun viz-tree--reachable (tree matches)
  "Return the nodes below the roots of TREE that satisfy MATCHES.
They come in the order of a breadth-first walk."
  (let ((seen (make-hash-table :test 'eq))
        (level (viz-tree-roots tree))
        found)
    (dolist (node level)
      (puthash node t seen))
    (while level
      (let (next)
        (dolist (node level)
          (when (funcall matches node)
            (push node found))
          (dolist (edge (viz-tree--edges tree node))
            (when-let* ((target (viz-tree--target tree edge))
                        ((not (gethash target seen))))
              (puthash target t seen)
              (push target next))))
        (setq level (nreverse next))))
    (nreverse found)))

(defun viz-tree--matching (tree matches)
  "Return the nodes of TREE's whole index that satisfy MATCHES.
Entry points come first, then the other functions of the project by
file, then the remaining nodes by name: the external ones, and those
that a language server added."
  (let* ((index (viz-tree-index tree))
         (seen (make-hash-table :test 'eq))
         found rest)
    (dolist (nodes (list (viz-index-entry-points index)
                         (viz-index-project-nodes index)))
      (dolist (node nodes)
        (unless (gethash node seen)
          (puthash node t seen)
          (when (funcall matches node)
            (push node found)))))
    (maphash (lambda (_id node)
               (when (and (not (gethash node seen))
                          (or (viz-tree-show-external tree)
                              (not (viz-node-external node)))
                          (funcall matches node))
                 (push node rest)))
             (viz-index-nodes index))
    (nconc (nreverse found)
           (sort rest :in-place t
                 :key (lambda (node)
                        (list (viz-node-qname node) (viz-node-id node)))))))

(defun viz-tree-root-nodes (tree)
  "Return the nodes of the top rows of TREE."
  (let ((index (viz-tree-index tree))
        (filter (viz-tree-filter tree)))
    (cond
     ((not (equal filter ""))
      (funcall (if (viz-tree-roots tree) #'viz-tree--reachable #'viz-tree--matching)
               tree (viz-tree--matcher filter)))
     ((viz-tree-roots tree))
     ((viz-index-entry-points index))
     (t (viz-index-project-nodes index)))))

;;; Rows

(defun viz-tree--row (tree node &optional parent edge count)
  "Return the row of NODE in TREE, below the row PARENT over EDGE.
COUNT is the number of calls that EDGE stands for."
  (let* ((above (and parent (viz-row-path parent)))
         (path (cons (viz-node-id node) above))
         (depth (if parent (1+ (viz-row-depth parent)) 0))
         (cycle (and (member (viz-node-id node) above) t))
         (expandable (and (not cycle)
                          (< depth viz-tree--max-depth)
                          (cl-some (lambda (edge) (viz-tree--target tree edge))
                                   (viz-tree--edges tree node t))
                          t)))
    (viz-row--create
     :node node :edge edge :count (or count 1) :parent parent :depth depth
     :path path :cycle cycle :expandable expandable
     :expanded (and expandable (gethash path (viz-tree-expanded tree))))))

(defun viz-tree-rows (tree &optional row)
  "Return the rows of TREE in the order they show.
With ROW, return that row as TREE has it now, and the rows below it."
  (let (rows)
    (cl-labels ((add (row)
                  (push row rows)
                  (when (viz-row-expanded row)
                    (pcase-dolist (`(,node ,edge ,count)
                                   (viz-tree-children tree (viz-row-node row)))
                      (add (viz-tree--row tree node row edge count))))))
      (if row
          (add (viz-tree--row tree (viz-row-node row) (viz-row-parent row)
                              (viz-row-edge row) (viz-row-count row)))
        (dolist (node (viz-tree-root-nodes tree))
          (add (viz-tree--row tree node)))))
    (nreverse rows)))

(defun viz-tree-row-text (row)
  "Return the line that shows ROW, with its faces."
  (let* ((node (viz-row-node row))
         (edge (viz-row-edge row))
         (qname (viz-node-qname node))
         (file (viz-node-file node)))
    (concat
     (make-string (* 2 (viz-row-depth row)) ?\s)
     (cond ((viz-row-cycle row) (propertize "↺ " 'face 'viz-cycle))
           ((viz-row-expanded row) (propertize "▾ " 'face 'viz-glyph))
           ((viz-row-expandable row) (propertize "▸ " 'face 'viz-glyph))
           (t (propertize "• " 'face 'viz-location)))
     (propertize (viz-tree--one-line (if (equal qname "") (viz-node-name node) qname))
                 'face (if (viz-node-external node) 'viz-external 'viz-node-name))
     (if (> (viz-row-count row) 1)
         (propertize (format " ×%d" (viz-row-count row)) 'face 'viz-count)
       "")
     (if (viz-row-cycle row) (propertize " [cycle]" 'face 'viz-cycle) "")
     (cond ((null edge) "")
           ((viz-edge-lsp edge) (propertize " [LSP]" 'face 'viz-lsp-tag))
           ((eq (viz-edge-confidence edge) 'heuristic)
            (propertize " ~" 'face 'viz-heuristic))
           (t ""))
     (cond ((viz-node-external node) (propertize " [ext]" 'face 'viz-external))
           (file (propertize
                  (viz-tree--one-line
                   (if (> (viz-node-line node) 0)
                       (format "  %s:%d" file (viz-node-line node))
                     (concat "  " file)))
                  'face 'viz-location))
           (t "")))))

;;; Changes

(defun viz-tree--expand-sole-root (tree)
  "Expand the root of TREE when it is the only one."
  (let ((roots (viz-tree-root-nodes tree)))
    (when (and roots (null (cdr roots)))
      (puthash (list (viz-node-id (car roots))) t (viz-tree-expanded tree)))))

(cl-defun viz-tree-create (index &key roots (mode 'outgoing) show-external (filter ""))
  "Return a tree of INDEX.
ROOTS are the nodes to start from, by default the entry points of the
project.  MODE, SHOW-EXTERNAL and FILTER are as in the `viz-tree'."
  (let ((tree (viz-tree--create :index index :roots roots :mode mode
                                :show-external show-external
                                :filter (viz-tree--one-line filter))))
    (viz-tree--expand-sole-root tree)
    tree))

(defun viz-tree-set-expanded (tree row on)
  "Expand ROW of TREE when ON is non-nil, else collapse it.
Return non-nil when that changes the rows below it."
  (let ((expanded (viz-tree-expanded tree))
        (path (viz-row-path row)))
    (if on
        (and (viz-row-expandable row)
             (not (gethash path expanded))
             (puthash path t expanded))
      ;; Always forget the path: the row may have lost its children since.
      (prog1 (and (gethash path expanded) (viz-row-expanded row))
        (remhash path expanded)))))

(defun viz-tree-set-mode (tree mode)
  "Show the calls of TREE in the direction MODE, `outgoing' or `incoming'.
Return non-nil when that is a change.  Every row is collapsed, but an
only root."
  (unless (eq mode (viz-tree-mode tree))
    (setf (viz-tree-mode tree) mode)
    (clrhash (viz-tree-expanded tree))
    (viz-tree--expand-sole-root tree)
    t))

(defun viz-tree-set-filter (tree filter)
  "Show only the functions of TREE that match FILTER.
Return non-nil when that is a change.  An empty FILTER shows all."
  (let ((filter (viz-tree--one-line filter)))
    (unless (equal filter (viz-tree-filter tree))
      (setf (viz-tree-filter tree) filter)
      t)))

;;; A newer index

(defun viz-tree--remap (old new node)
  "Return what NODE of the index OLD is in the index NEW, or nil.
A function is found again by its file, qualified name and kind.  When
several share those, as overloads do, they pair up by signature and
order, and then by the nearest line."
  (if (not (viz-node-file node))
      (gethash (viz-node-id node) (viz-index-nodes new))
    (let* ((same (lambda (index)
                   (seq-filter
                    (lambda (other)
                      (and (equal (viz-node-qname other) (viz-node-qname node))
                           (equal (viz-node-kind other) (viz-node-kind node))))
                    (gethash (viz-node-file node) (viz-index-by-file index)))))
           (by-signature (lambda (nodes)
                           (seq-group-by #'viz-node-signature
                                         (seq-remove (lambda (other)
                                                       (equal (viz-node-signature other) ""))
                                                     nodes))))
           (old-same (funcall same old))
           (new-same (funcall same new))
           (old-by (funcall by-signature old-same))
           (new-by (funcall by-signature new-same))
           (group (lambda (by other) (cdr (assoc (viz-node-signature other) by))))
           ;; The nodes whose signature is not on as many nodes of both sides.
           (unpaired (lambda (nodes)
                       (seq-remove (lambda (other)
                                     (let ((a (funcall group old-by other))
                                           (b (funcall group new-by other)))
                                       (and a b (= (length a) (length b)))))
                                   nodes)))
           (old-rest (funcall unpaired old-same))
           (new-rest (funcall unpaired new-same))
           (nearest (lambda (nodes)
                      (car (sort nodes
                                 :key (lambda (other)
                                        (list (abs (- (viz-node-line other)
                                                      (viz-node-line node)))
                                              (viz-node-id other)))))))
           (old-group (funcall group old-by node))
           (new-group (funcall group new-by node))
           (pos (seq-position old-group node #'eq)))
      (cond
       ;; The same place among the nodes of its signature.  When there are
       ;; more of them now, the run of them whose lines are nearest.
       ((and pos (<= (length old-group) (length new-group)))
        (let (best best-total)
          (dotimes (offset (1+ (- (length new-group) (length old-group))))
            (let ((total (cl-loop for a in old-group
                                  for b in (nthcdr offset new-group)
                                  sum (abs (- (viz-node-line a) (viz-node-line b))))))
              (when (or (null best) (< total best-total))
                (setq best offset best-total total))))
          (nth (+ best pos) new-group)))
       ;; The same place among the nodes whose signature changed.
       ((and (= (length old-rest) (length new-rest))
             (seq-position old-rest node #'eq))
        (nth (seq-position old-rest node #'eq) new-rest))
       (new-group (funcall nearest new-group))
       ((cl-find (viz-node-id node) new-rest :key #'viz-node-id :test #'equal))
       (t (funcall nearest new-rest))))))

(defun viz-tree-update (tree index &optional path)
  "Make TREE show INDEX, a newer scan of the same project.
The roots that TREE was opened at and its expanded rows are found again
in INDEX.  A tree whose roots are all gone shows the entry points.
Return what PATH, the path of a row, is in INDEX, or nil."
  (let* ((old (viz-tree-index tree))
         (found (make-hash-table :test 'eq))
         (remap (lambda (node)
                  (let ((new (gethash node found 'unknown)))
                    (if (eq new 'unknown)
                        (puthash node (viz-tree--remap old index node) found)
                      new))))
         (remap-path (lambda (path)
                       (let ((ids (mapcar
                                   (lambda (id)
                                     (let* ((node (gethash id (viz-index-nodes old)))
                                            (new (and node (funcall remap node))))
                                       ;; A node that a language server added
                                       ;; comes back under its id once the
                                       ;; server is asked again.  Until then it
                                       ;; is no node that the scan knew before.
                                       (if (and (string-prefix-p "lsp::" id)
                                                (or (null new)
                                                    (gethash (viz-node-id new)
                                                             (viz-index-nodes old))))
                                           id
                                         (and new (viz-node-id new)))))
                                   path)))
                         (and ids (not (memq nil ids)) ids))))
         (expanded (make-hash-table :test 'equal)))
    (maphash (lambda (path _)
               (when-let* ((new (funcall remap-path path)))
                 (puthash new t expanded)))
             (viz-tree-expanded tree))
    (setf (viz-tree-index tree) index
          (viz-tree-expanded tree) expanded)
    (clrhash (viz-tree-lsp-out tree))
    (clrhash (viz-tree-lsp-in tree))
    (when (viz-tree-roots tree)
      (unless (setf (viz-tree-roots tree)
                    (delete-dups (delq nil (mapcar remap (viz-tree-roots tree)))))
        (viz-tree--expand-sole-root tree)))
    (funcall remap-path path)))

(provide 'viz-tree)
;;; viz-tree.el ends here
