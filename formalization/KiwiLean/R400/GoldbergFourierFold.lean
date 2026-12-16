import KiwiLean.R400.GoldbergFourierNumericTape

/-!
# R400: separate the finite Fourier sum from repeated exact phase reduction

Each line holds the exact running interval in the original left fold. It
is legal to obtain guesses with an executable evaluator, but the original
fold is recovered only from checked step equations. This keeps Lean from
re-normalizing all prior interval arithmetic at every read of an endpoint.
-/

set_option autoImplicit false

namespace KiwiLean.R400.FourierFoldTape

open IntervalReplay NumericTape

inductive FoldTrace : List (Rectangle × Rectangle) → Rectangle → Rectangle → Prop
  | nil (a : Rectangle) : FoldTrace [] a a
  | cons {p : Rectangle × Rectangle} {ps : List (Rectangle × Rectangle)} {a b result : Rectangle} :
      foldPair a p = b → FoldTrace ps b result → FoldTrace (p :: ps) a result

theorem foldl_eq_of_trace {rows : List (Rectangle × Rectangle)} {a result : Rectangle}
    (checked : FoldTrace rows a result) :
    rows.foldl foldPair a = result := by
  induction checked with
  | nil => rfl
  | cons head _ ih => simp only [List.foldl_cons, head, ih]

end KiwiLean.R400.FourierFoldTape
