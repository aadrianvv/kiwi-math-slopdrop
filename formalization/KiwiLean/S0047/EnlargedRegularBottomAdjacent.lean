import KiwiLean.S0047.EnlargedExtendAdjacent
import KiwiLean.S0047.BaseCoverAllRegular
import KiwiLean.S0047.BalancedArmPureFinal
/-! Genuine doubly signed enlarged bottom and first separated pair,
with all local representation inputs discharged on actual Specht spaces. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Contraction Shape Shape.ArmPacket

theorem regular_bottom_adjacent {k r b D:ℕ} (hk:8≤k) (sep:k<r)
    (τ ν:YoungDiagram) (deg:τ.card=(staircase k).card) (reg:Cut.RegularCyclicShape k τ)
    (sz:ν.card=b) (ht:ν.colLen 0≤4) (parity:b%2=1 ∨ ∀i,ν.rowLen i%2=0)
    (L:List (ℕ×ℕ)) (same:inn L=hAdd τ ν) (w:(wt L).card=2*r+1) (h4:(wt L).colLen 0≤4)
    (h:(staircase k).colLen 0≤D) (ha:(balance b).colLen 0≤D)
    (room:2*(balance b).colLen 0≤k+1)
    (ab:(hAdd (staircase k) (balance b)).colLen 0≤D)
    (adj:(ShortColumns.shape r 1).transpose.colLen 0≤D)
    (fit:(hAdd (hAdd (staircase k) (balance b)) (ShortColumns.shape r 1).transpose).colLen 0≤D):
    ∀p,Masked (bottomLetters (r+1) D)
      (hAdd (hAdd (staircase k) (balance b)) (ShortColumns.shape r 1).transpose) (out L) p:=by
  let t:=canonicalTableau τ deg
  have B:=enlarged_bottom_packet h le_rfl ha room ab t
    (BaseCert.all_regular_staircases k hk τ reg t) (balanced_short_support b ν sz ht parity)
  apply extend_by_adjacent (by omega) sep L w h4 adj fit
  rwa [same]
#print axioms regular_bottom_adjacent
end
end KiwiLean.S0047.ColumnLR

