import KiwiLean.ClumsyPacking.AuditA4FinitePacking

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G] [AddCommGroup G] [Fintype G]

omit [DecidableEq ι] [Fintype G] in
theorem fixedDisplacement_witness (S : ι → Finset G) (F : Finset (ι×G))
    (hMax : ∀ i,maximalAt S F i) (c : ι) {u₀ u₁ : G} (h₀ : u₀∈S c) (h₁ : u₁∈S c)
    {a : ι×G} (ha : a∈F) (hdis : u₁-u₀∉diff (S a.1) (S a.1)) :
    ∃ x : G, x+u₁∈translateTile S a ∧ 2≤(blockers S F c x).card := by
  let z := u₁-u₀
  obtain ⟨b,hb⟩ := hMax a.1 (a.2-z)
  obtain ⟨hbF,hbHit⟩ := Finset.mem_filter.mp hb
  obtain ⟨w,hw,v,hv,hEq⟩ := mem_hitAnchors.mp hbHit
  have hna : b≠a := by
    intro hab
    subst b
    apply hdis
    refine Finset.mem_image.mpr ⟨(v,w),Finset.mem_product.mpr ⟨hv,hw⟩,?_⟩
    change v-w=z
    have H := congrArg (fun y : G => y-a.2+z-w) hEq
    abel_nf at H ⊢
    exact H.symm
  let y := b.2+w
  let x := y-u₀
  have hX0 : x+u₀=b.2+w := sub_add_cancel _ _
  have hX1 : x+u₁=a.2+v := by
    change (b.2+w-u₀)+u₁=a.2+v
    rw [hEq]
    dsimp [z]
    abel
  refine ⟨x,Finset.mem_map.mpr ⟨v,hv,hX1.symm⟩,?_⟩
  have Ha : a∈blockers S F c x := Finset.mem_filter.mpr ⟨ha,mem_hitAnchors.mpr ⟨v,hv,u₁,h₁,hX1.symm⟩⟩
  have Hb : b∈blockers S F c x := Finset.mem_filter.mpr ⟨hbF,mem_hitAnchors.mpr ⟨w,hw,u₀,h₀,hX0.symm⟩⟩
  exact Finset.one_lt_card.mpr ⟨b,Hb,a,Ha,hna⟩

theorem fixedDisplacement_surplus (S : ι → Finset G) (F : Finset (ι×G))
    (hPack : isPacking S F) (hMax : ∀ i,maximalAt S F i)
    (c : ι) {u₀ u₁ : G} (h₀ : u₀∈S c) (h₁ : u₁∈S c) :
    (F.filter (fun a => u₁-u₀∉diff (S a.1) (S a.1))).card ≤
      ∑ x : G,((blockers S F c x).card-1) := by
  classical
  let D := F.filter (fun a => u₁-u₀∉diff (S a.1) (S a.1))
  let C := (Finset.univ : Finset G).filter (fun x => 2≤(blockers S F c x).card)
  have Hw (a : ↥D) := fixedDisplacement_witness S F hMax c h₀ h₁
    (Finset.mem_filter.mp a.prop).1 (Finset.mem_filter.mp a.prop).2
  let g (a : ↥D) : ↥C := ⟨(Hw a).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Hw a).choose_spec.2⟩⟩
  have hi : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    have hd := hPack a.val (Finset.mem_filter.mp a.prop).1 b.val (Finset.mem_filter.mp b.prop).1 hn
    have H : (Hw a).choose=(Hw b).choose := congrArg Subtype.val he
    exact Finset.disjoint_left.mp hd (Hw a).choose_spec.1 (by rw [H]; exact (Hw b).choose_spec.1)
  have H := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_coe] at H
  refine H.trans ?_
  change ((Finset.univ : Finset G).filter (fun x => 2≤(blockers S F c x).card)).card≤_
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · omega
  · exact Nat.zero_le _

#print axioms fixedDisplacement_surplus
end KiwiLean.AuditA4
