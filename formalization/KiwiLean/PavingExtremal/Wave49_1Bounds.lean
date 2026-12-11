import KiwiLean.PavingExtremal.Wave49_1Hyperplanes

namespace KiwiLean.Wave49_1
open scoped BigOperators

variable {E : Type*} [DecidableEq E] [Fintype E]
variable {r : ℕ}

theorem single_outside_bound (P : Hyperplanes E r) (hr : 2≤r) {H : Finset E}
    (hH : H∈P.blocks) :
    (Fintype.card E-H.card)*H.card.choose (r-1) ≤ (bases P).card := by
  let V := (Finset.univ : Finset E) \ H
  let A := V ×ˢ H.powersetCard (r-1)
  let f : E × Finset E → Finset E := fun a => insert a.1 a.2
  have data (a : E × Finset E) (ha : a∈A) :
      a.1∉H ∧ a.2⊆H ∧ a.2.card=r-1 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
    exact ⟨(Finset.mem_sdiff.mp h₁).2,(Finset.mem_powersetCard.mp h₂).1,
      (Finset.mem_powersetCard.mp h₂).2⟩
  have inter (a : E × Finset E) (ha : a∈A) : f a ∩ H = a.2 := by
    obtain ⟨hx,hs,_⟩ := data a ha
    ext y
    simp only [f,Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨hy,hH'⟩
      rcases hy with h | h
      · exact (hx (h ▸ hH')).elim
      · exact h
    · exact fun hy => ⟨Or.inr hy,hs hy⟩
  have hinj : Set.InjOn f (↑A : Set (E × Finset E)) := by
    intro a ha b hb h
    have hs : a.2=b.2 := (inter a ha).symm.trans ((congrArg (· ∩ H) h).trans (inter b hb))
    have hx : a.1∈f b := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with hh|hh
    · exact Prod.ext hh hs
    · exact ((data a ha).1 ((data b hb).2.1 hh)).elim
  have hbase : A.image f ⊆ bases P := by
    intro S hS
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hx,hs,hk⟩ := data a ha
    have hxa : a.1∉a.2 := fun h => hx (hs h)
    apply (mem_bases P _).mpr
    refine ⟨?_,?_⟩
    · change (insert a.1 a.2).card=r
      rw [Finset.card_insert_of_notMem hxa,hk]
      omega
    · intro F hF hf
      have haF : a.2⊆F := fun y hy => hf (Finset.mem_insert_of_mem hy)
      have HFeq := small_unique P hr _ (le_of_eq hk.symm) H F hH hF hs haF
      exact hx (HFeq ▸ hf (Finset.mem_insert_self _ _))
  have hc := Finset.card_le_card hbase
  rw [Finset.card_image_of_injOn hinj,Finset.card_product,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ H),Finset.card_univ] at hc
  exact hc

theorem complement_scaled_bound (P : Hyperplanes E r) (hr : 2≤r) {h : ℕ}
    (hl : r-1≤h) (ht : h≤Fintype.card E) (hh : ∀ F∈P.blocks, F.card≤h) :
    (Fintype.card E-h)*(Fintype.card E).choose (r-1) ≤ r*(bases P).card := by
  let N := Fintype.card E
  let A := ∑ F∈P.blocks,F.card.choose r
  let B := N.choose (r-1)
  have htA : r*A ≤ (h-(r-1))*B := by
    dsimp only [A,B]
    rw [←small_total P hr,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    have eq := Nat.choose_succ_right_eq F.card (r-1)
    rw [show r-1+1=r by omega] at eq
    rw [mul_comm r,eq,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hh F hF) _)
  have hb : (bases P).card+A=N.choose r := bases_card_plus_nonbases P hr
  have eq := Nat.choose_succ_right_eq N (r-1)
  rw [show r-1+1=r by omega,←hb,add_mul,mul_comm (bases P).card r,mul_comm A r] at eq
  change r*(bases P).card + r*A = B*(N-(r-1)) at eq
  have hsub : N-(r-1)= (N-h)+(h-(r-1)) := by omega
  rw [hsub,mul_add,mul_comm B (N-h),mul_comm B (h-(r-1))] at eq
  change (N-h)*B ≤ r*(bases P).card
  omega

#print axioms single_outside_bound
#print axioms complement_scaled_bound
end KiwiLean.Wave49_1
