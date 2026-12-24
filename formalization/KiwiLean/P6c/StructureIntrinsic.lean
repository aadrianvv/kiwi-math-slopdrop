import KiwiLean.P6c.StructureMaximal

/-! Intrinsic recognition of centers from the comparability graph. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

variable {V : Type} [PartialOrder V]

theorem nbr_le_edges {S : Finset V} {x : V} (hx : x ∈ S) :
    (nbr S x).card ≤ (edges S).card := by
  classical
  let other (p : V × V) := if p.1=x then p.2 else p.1
  have h : nbr S x ⊆ (edges S).image other := by
    intro y hy
    obtain ⟨hy,hxy | hyx⟩ := mem_nbr.mp hy
    · exact mem_image.mpr ⟨(x,y),mem_edges.mpr ⟨hx,hy,hxy⟩,by simp [other]⟩
    · exact mem_image.mpr ⟨(y,x),mem_edges.mpr ⟨hy,hx,hyx⟩,by simp [other,hyx.ne]⟩
  exact (card_le_card h).trans card_image_le

variable [Fintype V]

def intrinsic (V : Type) [Fintype V] [PartialOrder V] (r K : ℕ) :=
  univ.filter (fun x : V ↦ r+2*K*K < (nbr univ x).card)

theorem degree_equiv {W : Type} [Fintype W] [PartialOrder W] (f : V ≃ W)
    (hf : ∀ u v, (u < v ∨ v < u) ↔ (f u < f v ∨ f v < f u)) (x : V) :
    (nbr univ x).card = (nbr univ (f x)).card := by
  refine card_bij (fun y _ ↦ f y) ?_ ?_ ?_
  · intro y hy
    exact mem_nbr.mpr ⟨mem_univ _,(hf x y).mp (mem_nbr.mp hy).2⟩
  · exact fun _ _ _ _ h ↦ f.injective h
  · intro y hy
    refine ⟨f.symm y,mem_nbr.mpr ⟨mem_univ _,(hf _ _).mpr ?_⟩,f.apply_symm_apply y⟩
    rw [f.apply_symm_apply]
    exact (mem_nbr.mp hy).2

variable [DecidableEq V] {r q K : ℕ} {C : Finset V}

theorem Core.leaf_upper (h : Core r q K C) {x : V} (hx : x ∈ Cᶜ) :
    (nbr univ x).card ≤ r+2*K*K := by
  have hs : nbr univ x ⊆ C ∪ nbr Cᶜ x := by
    intro y hy
    by_cases hm : y ∈ C
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_nbr.mpr ⟨mem_compl.mpr hm,(mem_nbr.mp hy).2⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (add_le_add h.size_eq.le ((nbr_le_edges hx).trans h.sparse)))

/-- Once q > r+2K² the centers can be recognized by a fixed degree cut. -/
theorem Core.canonical (h : Core r q K C) (hq : r+2*K*K < q) :
    C = intrinsic V r K := by
  ext x
  simp only [intrinsic,mem_filter,mem_univ,true_and]
  constructor
  · intro hx
    exact hq.trans_le ((h.leaf_degree hx).trans (card_le_card (nbr_mono (subset_univ _) x)))
  · intro hx
    by_contra hn
    exact hx.not_ge (h.leaf_upper (mem_compl.mpr hn))

/-- This applies also to order reversal: only comparability is used. -/
theorem Core.preserved {W : Type} [Fintype W] [PartialOrder W] [DecidableEq W]
    {D : Finset W} {q' : ℕ} (h : Core r q K C) (h' : Core r q' K D)
    (hq : r+2*K*K < q) (hq' : r+2*K*K < q') (f : V ≃ W)
    (hf : ∀ u v, (u < v ∨ v < u) ↔ (f u < f v ∨ f v < f u)) (x : V) :
    x ∈ C ↔ f x ∈ D := by
  rw [h.canonical hq,h'.canonical hq']
  simp only [intrinsic,mem_filter,mem_univ,true_and,degree_equiv f hf x]

/-- A uniform, explicit choice of centers on every large maximizing input. -/
theorem affine_canonical (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r : ℚ)-1 < a) (hhi : a ≤ (r : ℚ)) :
    ∃ B K n₀ : ℕ, 0 < B ∧ 0 < K ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W →
        (comparisonCount W : ℚ) = a*Fintype.card W+b → MaximalAtCount W →
        ∃ q : ℕ, r+2*K*K < q ∧ Fintype.card W ≤ 4*B*q ∧ Core r q K (intrinsic W r K) := by
  obtain ⟨B,K,N,hB,hK,hcore⟩ := affine_maximal r a b hr hlo hhi
  refine ⟨B,K,max N (4*B*(r+2*K*K)+1),hB,hK,?_⟩
  intro W _ _ _ hn hm hmax
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨q,D,_,hq,hD⟩ := hcore W hn₁ hm hmax
  have hq' : r+2*K*K < q := by
    by_contra! h
    have hh := hq.trans (Nat.mul_le_mul_left _ h)
    omega
  exact ⟨q,hq',hq,(hD.canonical hq') ▸ hD⟩

#print axioms Core.preserved
#print axioms affine_canonical

end
end KiwiLean.P6c.Structure
