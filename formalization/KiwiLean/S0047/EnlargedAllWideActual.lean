import KiwiLean.S0047.EnlargedAllWide
import KiwiLean.S0047.LargeWitness

/-! No excluded hook width in the wide sector of the actual all-degree
witness. Equality in the row-gap hypothesis is allowed. -/
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

theorem large_wide_actual (n : ℕ) (hn : 65 ≤ n) (rp : 0 < armRadius n)
    (μ : YoungDiagram) (V : Tableau n μ)
    (gap : μ.rowLen 1 + 2*armRadius n ≤ μ.rowLen 0)
    (wide : 2 + 2*armRadius n ≤ μ.rowLen 0) (nonexc : 0 < μ.rowLen 2 ∨ 3 ≤ μ.rowLen 1) :
    0 < signedMultiplicity (largeTableau n hn) V true ∧
    0 < signedMultiplicity (largeTableau n hn) V false :=by
  let m:=parityIndex n;let r:=armRadius n
  have H:=parityIndex_ge_ten hn
  have ar:2*(r/2)+(1+r%2)-1=r:=by omega
  have S:μ.card=(largeDiagram n hn).card:=
    (by simpa using (Fintype.card_congr V).symm : μ.card=n).trans (largeDiagram_card n hn).symm
  have F:=Shape.enlarged_all_wide (m:=m) (b:=r/2) (s:=1+r%2) (by dsimp [m];omega) (by omega)
    (ar.symm ▸ rp) μ S (by simpa only [ar] using gap) (by simpa only [ar] using wide) nonexc
  exact ⟨(F true).2 n (largeTableau n hn) V,(F false).2 n (largeTableau n hn) V⟩
#print axioms large_wide_actual
end
end KiwiLean.S0047
