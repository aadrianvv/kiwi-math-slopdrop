import KiwiLean.R404.RingFourPlainContacts
import KiwiLean.R404.RingWiredLocalization
/-! # Restricting whole-board shoulder arrivals, all at once, to a finite physical box -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
theorem shoulder_in_box {c:Site} {a:ℕ} {C:Set Site} (fit:C⊆boxAround c a) :
    shore C⊆boxAround c (a+1) := by
  rintro x ⟨y,hy,adj⟩
  exact (latticeDist_triangle c y x).trans (Nat.add_le_add (show latticeDist c y≤a from fit hy)
    (adjacent_latticeDist_le_one (adjacent_symm adj)))
theorem shoulder_contact_truncate {C B U O P:Set Site} (same:U⊆O)
    (safe:¬shoulderEscape O C B) :
    across U P (shore C) ↔ across (U∩B) P (shore C) := by
  constructor
  · rintro ⟨x,px,y,sy,p⟩
    exact ⟨x,px,y,sy,p.restrict_of_component fun u q => of_not_not fun far =>
      safe ⟨y,sy,u,far,(p.symm.trans q).mono same⟩⟩
  rintro ⟨x,px,y,sy,p⟩
  exact ⟨x,px,y,sy,p.mono inter_subset_left⟩
def plainContactPanel (V O C P Q A B:Set Site) : Prop :=
  (across (O∩V) P (shore C) ∧ across (O∩V) Q (shore C)) ∧
  (across (Oᶜ∩V) A (shore C) ∧ across (Oᶜ∩V) B (shore C))
theorem truncate_plain_panel {V O C K:Set Site} (P Q A B:Set Site)
    (white:¬shoulderEscape O C K) (black:¬shoulderEscape Oᶜ C K) :
    plainContactPanel V O C P Q A B ↔ plainContactPanel (V∩K) O C P Q A B := by
  unfold plainContactPanel
  rw [←inter_assoc O V K,←inter_assoc Oᶜ V K]
  exact and_congr (and_congr (shoulder_contact_truncate inter_subset_left white)
    (shoulder_contact_truncate inter_subset_left white))
    (and_congr (shoulder_contact_truncate inter_subset_left black) (shoulder_contact_truncate inter_subset_left black))
#print axioms shoulder_in_box
#print axioms truncate_plain_panel
end KiwiLean.R404.Triangular.RimRead
