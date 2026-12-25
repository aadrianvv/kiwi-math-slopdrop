import KiwiLean.S0047.EnlargedAdaptiveNearHookActual
import KiwiLean.S0047.EnlargedTwistedLastNarrowActual
import KiwiLean.S0047.AllLargeFourRowBoundary
/-! Close an entire intermediate index at the actual prescribed tableau.
At every index, the only supplied representation-theoretic
input left is the high-W4 nonhook result; the width, hook, small-height,
and exceptional-sign branches are all discharged here. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Finset

theorem optimal_of_high_nonhooks (n:ℕ) (hn:65≤n)
    (high:∀(μ:YoungDiagram)(V:Tableau n μ), (2,0)∈μ → (1,1)∈μ →
      2*parityIndex n+4≤rowPrefix μ 4 → ∀p,0<signedMultiplicity (largeTableau n hn) V p):
    OptimalSplitSource (largeTableau n hn):=by
  apply (large_witness_reduction n hn).2
  intro μ V need
  unfold ExteriorRequired at need
  by_cases short:μ.colLen 0≤4
  · have nz:0<μ.colLen 0:=by
      by_contra! h
      have L:μ.rowLens=[]:=List.length_eq_zero_iff.mp (by rw [YoungDiagram.length_rowLens];omega)
      have A:μ.card=n:=by simpa using (Fintype.card_congr V).symm
      have X:=μ.sum_rowLens_eq_card;rw [L] at X;simp at X;omega
    obtain ⟨a,b⟩:=all_large_four_row_boundary n hn V short
    exact ⟨a,b.mpr (by omega)⟩
  have ht:5≤μ.colLen 0:=by omega
  have a:0<μ.rowLen 4:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega:4<μ.colLen 0))
  have aw:=μ.rowLen_anti 0 4 (by decide)
  have w:2≤μ.rowLen 0:=by omega
  by_cases low:(μ.rowLens.take 4).sum≤2*parityIndex n+3
  · by_cases mid:μ.rowLen 0≤2*parityIndex n-2
    · have h:=all_low_four_midwidth_complete n hn μ V w mid low
      exact ⟨h true,h false⟩
    · have h:=all_large_low_wide n hn μ V (by omega) ht low
      exact ⟨h true,h false⟩
  have W:2*parityIndex n+4≤rowPrefix μ 4:=by rw [←Marked.sum_take_rows μ 4];omega
  by_cases regular:2≤μ.rowLen 1
  · have h:=high μ V (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)) (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)) W
    exact ⟨h true,h false⟩
  have B:=μ.rowLen_anti 1 2 (by decide)
  have C:=μ.rowLen_anti 1 3 (by decide)
  have E:rowPrefix μ 4=μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3:=by simp [rowPrefix,sum_range_succ]
  have h:=all_large_wide_hooks n hn μ V (by omega) (by omega) (fun mem=>by have :=YoungDiagram.mem_iff_lt_rowLen.mp mem;omega)
  exact ⟨h true,h false⟩

#print axioms optimal_of_high_nonhooks
end
end KiwiLean.S0047
