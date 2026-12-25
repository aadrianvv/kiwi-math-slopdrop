import KiwiLean.S0047.EnlargedTwistedIntermediateActual
import KiwiLean.S0047.EnlargedTwistedDeepNarrowActual

/-! Uniform literal low-four-row coverage at every prescribed source index
from degree 65. The complement includes high-wide shapes (handled by a
different physical transfer), width one, and the three explicit residual
width-five radius cases at m=10. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR ShortTail

theorem all_low_four_midwidth (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (two:2≤μ.rowLen 0) (fit:μ.rowLen 0≤2*parityIndex n-2)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3)
    (known:¬(parityIndex n=10∧μ.rowLen 0=5∧15≤armRadius n)):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  by_cases large:22≤parityIndex n
  · by_cases narrow:μ.rowLen 0≤5
    · exact large_narrow_width_at_index n hn large μ V two narrow
    · exact large_low_midwidth_at_index n hn large μ V (by omega) fit low
  · have m10:=parityIndex_ge_ten hn
    have mid:MidIndex (parityIndex n):=⟨m10,by omega⟩
    by_cases narrow:μ.rowLen 0≤5
    · by_cases mSmall:parityIndex n=10∨parityIndex n=11∨parityIndex n=12∨parityIndex n=14
      · exact deep_narrow_width n hn mSmall μ V two narrow known
      · have idx:IntermediateIndex (parityIndex n):=by unfold IntermediateIndex;omega
        exact intermediate_narrow_width n hn idx μ V two narrow
    · exact intermediate_low_midwidth n hn mid μ V (by omega) fit low

#print axioms all_low_four_midwidth
end
end KiwiLean.S0047
