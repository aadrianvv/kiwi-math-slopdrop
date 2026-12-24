import KiwiLean.S0047.EnlargedShortColumns
import KiwiLean.S0047.BalancedArmCertifiedSeeds
import KiwiLean.S0047.BaseCoverAllRegular
import KiwiLean.S0047.LargeWitness

/-! A genuinely all-size part of the strong split square: this endpoint
is conditional only on the explicit short-column capacity inequality of
the **given target**. No finite-base, signed-support or hook assumption
is exposed. It is not the unrestricted Bessenrodt–Bowman theorem. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl KiwiLean.S0047.ShortCapacity
noncomputable section

theorem large_short_columns_both (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (tall:2≤μ.rowLen 4) (room:(stock μ).Room (armRadius n)) :
    0<signedMultiplicity (largeTableau n hn) V true ∧
    0<signedMultiplicity (largeTableau n hn) V false :=by
  let m:=parityIndex n; let r:=armRadius n
  have hm:8≤m:=by have M:=parityIndex_ge_ten hn;dsimp [m];omega
  have D:μ.card=(largeDiagram n hn).card:=(by simpa using (Fintype.card_congr V).symm : μ.card=n).trans (largeDiagram_card n hn).symm
  have S:=short_columns_from_regular checkedShortArmSeeds (m:=m) (r:=r) (by omega) (BaseCert.all_regular_staircases m hm) μ D tall room
  exact ⟨(S true).2 n (largeTableau n hn) V,(S false).2 n (largeTableau n hn) V⟩

#print axioms large_short_columns_both
end
end KiwiLean.S0047.Shape.ArmPacket
