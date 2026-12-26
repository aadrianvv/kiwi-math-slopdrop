import KiwiLean.R007.PartitionDominance
import KiwiLean.R007.GraphMajorization
/-! Literal simple-graph realization up to isolated vertices, with all
rows of the ordinary partition, not just its nonzero Durfee tests. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
open YoungDiagram Finset
def IsGraphical (μ:YoungDiagram):Prop := ∃N,RealizesSeq N μ.rowLen ∧ ∀i,N ≤ i →μ.rowLen i=0
theorem row_height_clear (μ:YoungDiagram)(i:ℕ)(h:μ.colLen 0 ≤ i ):μ.rowLen i=0 := by
  by_contra! pos
  have A:(i,0)∈μ:=mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero pos)
  exact (Nat.not_lt_of_ge h) (mem_iff_lt_colLen.mp A)
theorem total_rows (μ:YoungDiagram)(N:ℕ)(h:μ.colLen 0≤N):pref μ.rowLen N=μ.card := by
  change rowPrefix μ N=μ.cells.card
  rw [rowPrefix_card]
  congr 1
  apply Finset.filter_eq_self.mpr
  rintro ⟨i,j⟩ hij
  exact (mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hij)).trans_le h
theorem graphic_of_dominating (μ τ:YoungDiagram)(N:ℕ)(hμ:μ.colLen 0≤N)(hτ:τ.colLen 0≤N)
    (g:RealizesSeq N τ.rowLen)(m:μ.card=τ.card)(h:Dominates τ μ):IsGraphical μ := by
  refine ⟨N,realize_majorized N τ.rowLen μ.rowLen g (fun i j ij _=>μ.rowLen_anti i j ij.le)
    (fun k _=>h k) ?_,fun i hi=>row_height_clear μ i (hμ.trans hi)⟩
  rw [total_rows _ _ hτ,total_rows _ _ hμ,m]
#print axioms total_rows
#print axioms graphic_of_dominating
end KiwiLean.R007