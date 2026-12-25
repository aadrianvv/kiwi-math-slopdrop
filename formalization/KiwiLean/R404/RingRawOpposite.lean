import KiwiLean.R404.RingWiredExterior
import KiwiLean.R398.KSHexOpposite
import KiwiLean.R404.RingBankFootprint
import KiwiLean.R398.PeelMarks
/-! # Actual open-midpoint opposite bank crossings in disjoint colors cannot coexist -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead
theorem actual_bank_closed_midpoint {V : Set Site} (D : Pointed V) (a b : ℝ) :
    D.openArcBank a b⊆SC.tilesOn D (Icc a b) := by
  rintro x ⟨y,e,tag⟩
  exact ⟨y,e,D.offset (middle x y),Ioo_subset_Icc_self tag,D.edge_offset e.mem⟩
theorem raw_opposite {V : Set Site} (D : Pointed V) (z : Triple) (W : Set Site) :
    across (W∩V) (D.openArcBank 0 (z 0)) (D.openArcBank (z 1) (z 2)) →
    ¬across (Wᶜ∩V) (D.openArcBank (z 0) (z 1)) (D.openArcBank (z 2) (2*π)) := by
  rintro ⟨a,ha,c,hc,p⟩ ⟨b,hb,d,hd,q⟩
  have disj : Disjoint (W∩V) (Wᶜ∩V) := Set.disjoint_left.mpr fun _ x y => y.1 x.1
  exact KS.Hex.opposite_closed_arc_crossings_disjoint (D:=D) (z:=z)
    inter_subset_right inter_subset_right disj
    (D.actual_bank_closed_midpoint _ _ ha) (D.actual_bank_closed_midpoint _ _ hc)
    (D.actual_bank_closed_midpoint _ _ hb) (D.actual_bank_closed_midpoint _ _ hd) p q
#print axioms raw_opposite
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
