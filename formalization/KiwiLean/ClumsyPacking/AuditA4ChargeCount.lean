import KiwiLean.ClumsyPacking.AuditA4Greedy
import KiwiLean.ClumsyPacking.AuditA4FixedCharge

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G] [AddCommGroup G] [Fintype G]

theorem ranked_charge_count (S : ι → Finset G) (F : Finset (ι×G))
    (c : ι) (hMax : maximalAt S F c) (L : ι×G → Finset G) (r : G → ι×G → ℤ)
    (hHit : ∀ a∈F, ∀ x∈L a, a∈blockers S F c x)
    (hLower : ∀ a∈F, ∀ x∈L a, ∃ b∈blockers S F c x, r x b<r x a) :
    (∑ a ∈ F,(L a).card)≤∑ x : G,((blockers S F c x).card-1) := by
  classical
  calc
    _ = ∑ x : G,(F.filter (fun a => x∈L a)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have E := Finset.card_filter (s:=(Finset.univ : Finset G)) (p:=fun x=>x∈L a)
      rw [show (Finset.univ : Finset G).filter (fun x => x∈L a)=L a by simp] at E
      exact E
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      let B := blockers S F c x
      obtain ⟨b,hb,hbmin⟩ := Finset.exists_min_image B (r x) (hMax x)
      have hsub : F.filter (fun a => x∈L a) ⊆ B.erase b := by
        intro a ha
        obtain ⟨haF,haL⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_erase.mpr
        refine ⟨?_,hHit a haF x haL⟩
        intro hab
        obtain ⟨d,hd,hdlt⟩ := hLower a haF x haL
        subst a
        exact (not_lt_of_ge (hbmin d hd)) hdlt
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hb)

#print axioms ranked_charge_count
end KiwiLean.AuditA4
