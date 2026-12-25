import KiwiLean.S0047.EnlargedTwelveResidualTiles

/-! Read back the literal rows from a certificate on the transpose.
This is used for the radius-nineteen exceptional diagrams, where the
odd parity column prevents the eight-colour column allocation. -/
namespace KiwiLean.S0047.TwelveResidual
open YoungDiagram

def fromColumns (xs : List ℕ) :=
  (List.range (xs.headD 0)).map fun i => xs.countP (fun n => decide (i < n))

private theorem range_count (x n : ℕ) :
    (List.range n).countP (fun j => decide (j<x)) = min x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,ih]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem literal_rows (μ : YoungDiagram) {a : ℕ} {l : List ℕ}
    (cols : μ.transpose.rowLens = a::l) : μ.rowLens = fromColumns (a::l) := by
  have E : μ.colLen 0 = a := by
    have H : 0 < μ.transpose.rowLens.length := by simp [cols]
    have K := μ.transpose.get_rowLens (i := 0) (h := H)
    rw [rowLen_transpose] at K
    simpa [cols] using K.symm
  unfold fromColumns
  rw [rowLens,E,List.headD_cons]
  apply List.map_congr_left
  intro i _
  rw [← cols,rowLens,colLen_transpose,List.countP_map]
  have F : (fun n => decide (i < n)) ∘ μ.transpose.rowLen =
      fun j => decide (j < μ.rowLen i) := by
    funext j
    simp only [Function.comp_apply,rowLen_transpose,← mem_iff_lt_colLen,← mem_iff_lt_rowLen]
  rw [F, range_count, min_eq_left (μ.rowLen_anti 0 i (Nat.zero_le _))]

#print axioms literal_rows
end KiwiLean.S0047.TwelveResidual
