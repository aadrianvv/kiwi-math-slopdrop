import KiwiLean.R007.CoupledUniform
/-! Ordered dominance and unordered comparability differ by exactly the
diagonal tie collision. This corrects the actual r(n), not just an exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory YoungDiagram Set Finset
open scoped ENNReal
local instance instPairCompareMs (n:ℕ):MeasurableSpace (Nat.Partition n):=⊤
local instance instPairCompareDiscrete (n:ℕ):DiscreteMeasurableSpace (Nat.Partition n) := inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)
theorem dominates_antisymm {A B:YoungDiagram}(h:Dominates A B)(k:Dominates B A):A=B := by
  have E (i:ℕ):rowPrefix A i=rowPrefix B i:=le_antisymm (k i) (h i)
  apply SetLike.ext
  rintro ⟨i,j⟩
  have e:=E (i+1)
  have f:=E i
  simp only [rowPrefix,sum_range_succ] at e f
  have rr:A.rowLen i=B.rowLen i:=by omega
  rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen,rr]
def comparableProbability (n:ℕ):ℝ≥0∞ :=
  let U:=uniformOn (Set.univ:Set (Nat.Partition n))
  U.prod U {p|Dominates (ofPartition p.1) (ofPartition p.2) ∨ Dominates (ofPartition p.2) (ofPartition p.1)}
theorem comparison_tie_correction (n:ℕ):
    comparableProbability n+(Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹=2*orderedProbability n := by
  let U:=uniformOn (Set.univ:Set (Nat.Partition n))
  let A:Set (Nat.Partition n×Nat.Partition n):={p|Dominates (ofPartition p.1) (ofPartition p.2)}
  let B:=Prod.swap ⁻¹' A
  have flip:(U.prod U) B=(U.prod U) A := by
    change (U.prod U) (Prod.swap ⁻¹' A)=_
    rw [←Measure.map_apply measurable_swap MeasurableSet.of_discrete,Measure.prod_swap]
  have diag:A∩B={x|x.1=x.2} := by
    ext x; constructor
    · rintro ⟨a,b⟩
      exact equivPartition.symm.injective (Subtype.ext (dominates_antisymm a b))
    · intro e; change x.1=x.2 at e
      change (Dominates (ofPartition x.1) (ofPartition x.2)) ∧ (Dominates (ofPartition x.2) (ofPartition x.1))
      rw [e]; exact ⟨fun _=>le_rfl,fun _=>le_rfl⟩
  have collision:(U.prod U) (A∩B)=(Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹ := by
    rw [diag,Measure.prod_apply MeasurableSet.of_discrete]
    have K (x:Nat.Partition n):U (Prod.mk x ⁻¹' {z:Nat.Partition n×Nat.Partition n|z.1=z.2})=(Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹ := by
      have E:Prod.mk x ⁻¹' {z:Nat.Partition n×Nat.Partition n|z.1=z.2}={x}:=by ext y; exact eq_comm
      rw [E,uniformOn_univ,Measure.count_singleton,one_div]
    calc _ = ∫⁻ _ : Nat.Partition n, (Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹ ∂U := lintegral_congr K
         _ = _ := by simp [U]
  have M:=measure_union_add_inter (μ:=U.prod U) A (MeasurableSet.of_discrete : MeasurableSet B)
  rw [flip,collision] at M
  change (U.prod U) (A∪B)+_ = 2*(U.prod U) A
  simpa only [two_mul] using M
#print axioms dominates_antisymm
#print axioms comparison_tie_correction
end KiwiLean.R007