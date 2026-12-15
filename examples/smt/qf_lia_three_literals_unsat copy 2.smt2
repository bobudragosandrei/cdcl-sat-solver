; DPLL(T) example with QF_LIA.
; Two disjunctions and one negated arithmetic literal.
; The formula is UNSAT.

(set-logic QF_LIA)
(set-info :status unsat)

(declare-const x Int)
(declare-const y Int)

; C1: (x + 1 > 0) OR (x + y > 0)
(assert (or (> (+ x 1) 0)
            (> (+ x y) 0)))

; C2: (x < 0) OR (x + y > 4)
(assert (or (< x 0)
            (> (+ x y) 4)))

; C3: NOT (x + y > 0)
(assert (not (> (+ x y) 0)))

(check-sat)