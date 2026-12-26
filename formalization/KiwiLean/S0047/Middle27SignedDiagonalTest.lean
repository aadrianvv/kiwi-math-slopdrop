import KiwiLean.S0047.Middle27SignedColumnLeaf
/-! An effective certificate for the *physical* diagonal length and hence the
actual transpose sign; it inspects only the two coordinates on a diagonal. -/
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

theorem physical_durfee_test (s : List ℕ) (d : ℕ)
    (lo : ∀ i : Fin d, i.val < s.countP (fun n => decide (i.val < n)))
    (hi : s.countP (fun n => decide (d < n)) ≤ d) : durfee (rowsShape s) = d := by
  let μ := rowsShape s
  have diag (i : ℕ) : (i,i) ∈ μ ↔ i < s.countP (fun n => decide (i<n)) := by
    change (i,i) ∈ (columnShape s).transpose ↔ _
    rw [mem_transpose]
    change (i,i) ∈ columnShape s ↔ _
    rw [mem_iff_lt_rowLen,columnShape_rowLen]
  let f (i : ℕ) := (i,i)
  have D : (μ.cells.filter fun x => x.1=x.2) = (Finset.range d).image f := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range,f,Prod.mk.injEq]
    change (((i,j) ∈ μ) ∧ i=j) ↔ _
    constructor
    · rintro ⟨inShape,rfl⟩
      refine ⟨i,?_,rfl,rfl⟩
      by_contra! h
      exact (not_lt.mpr hi) ((diag d).mp (μ.up_left_mem h h inShape))
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨(diag k).mpr (lo ⟨k,hk⟩),rfl⟩
  change (μ.cells.filter fun x => x.1=x.2).card = d
  rw [D,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Finset.card_range]

theorem actual_column_sign (s : List ℕ) (n d : ℕ) (p : Bool) (hc : ShortTurn s s)
    (sz : s.sum=n) (nh : 0<n)
    (lo : ∀ i : Fin d, i.val < s.countP (fun x => decide (i.val < x)))
    (hi : s.countP (fun x => decide (d < x)) ≤ d)
    (par : decide (Even ((n-d)/2))=p) :
    Occurs (rowsShape s) (columnShape [n]) p := by
  apply signed_column s n p hc sz nh
  have C : (rowsShape s).card = n := by rw [rowsShape,card_transpose,columnShape_card,sz]
  unfold signFlip
  rw [C,physical_durfee_test s d lo hi]
  exact par

#print axioms physical_durfee_test
#print axioms actual_column_sign
end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
