import Mathlib

/-! A rank code for chains in parallel after isolating one point in a
short initial interval of one chain. The global ranges of each color
and a single local index determine the entire extension. -/
namespace KiwiLean.P6b.Split
open Finset
open scoped Classical
noncomputable section

variable {V I L : Type} [Fintype V] [LinearOrder L]
  {c : V → I} {p : V} {f g : V → L} {l : V → ℕ}

def prior (c : V → I) (p : V) (f : V → L) : Finset L :=
  (univ.filter (fun x ↦ c x = c p ∧ f x < f p)).image f

theorem prior_card {S : Finset V}
    (h : ∀ x, c x = c p → f x < f p → x ∈ S) :
    (prior c p f).card ≤ S.card := by
  refine card_image_le.trans (card_le_card ?_)
  intro x hx
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  exact h x h₁ h₂

private theorem apex_le (hfg : ∀ x, ∃ y, c y = c x ∧ g y = f x)
    (h : (prior c p g).card ≤ (prior c p f).card) : g p ≤ f p := by
  by_contra! hlt
  have hh : prior c p f ⊂ prior c p g := by
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨y,hy,he⟩ := hfg x
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy.trans h₁,he.trans_lt
        (h₂.trans hlt)⟩,he⟩
    · intro hh
      obtain ⟨y,hy,he⟩ := hfg p
      have hp : f p ∈ prior c p g :=
        mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy,he.trans_lt hlt⟩,he⟩
      obtain ⟨x,hx,hx'⟩ := mem_image.mp (hh hp)
      exact (mem_filter.mp hx).2.2.ne hx'
  exact h.not_gt (card_lt_card hh)

def Ordered (c : V → I) (p : V) (l : V → ℕ) (f : V → L) : Prop :=
  ∀ x y, x ≠ p → y ≠ p → c x = c y → (f x < f y ↔ l x < l y)

private theorem ranked_le (hf : Function.Injective f)
    (hf' : Ordered c p l f) (hg' : Ordered c p l g)
    (hfg : ∀ x, ∃ y, c y = c x ∧ g y = f x) (hp : f p = g p) (x : V) :
    f x ≤ g x := by
  by_contra! hx
  let A := univ.filter (fun z ↦ g z < f z)
  have hA : A.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image A f hA
  have hz' := (mem_filter.mp hz).2
  have hzp : z ≠ p := by rintro rfl; exact hz'.ne hp.symm
  obtain ⟨y,hy,he⟩ := hfg z
  have hyp : y ≠ p := by rintro rfl; exact hzp (hf (he.symm.trans hp.symm))
  have hzy := (hf' z y hzp hyp hy.symm).mpr ((hg' z y hzp hyp hy.symm).mp
    (hz'.trans_eq he.symm))
  exact hzy.not_ge (hmax y (mem_filter.mpr ⟨mem_univ _,he.trans_lt hzy⟩))

theorem ranked_unique (hf : Function.Injective f) (hg : Function.Injective g)
    (hf' : Ordered c p l f) (hg' : Ordered c p l g)
    (hfg : ∀ x, ∃ y, c y = c x ∧ g y = f x)
    (hgf : ∀ x, ∃ y, c y = c x ∧ f y = g x)
    (h : (prior c p f).card = (prior c p g).card) : f = g := by
  have hp := le_antisymm (apex_le hgf h.le) (apex_le hfg h.ge)
  funext x
  exact le_antisymm (ranked_le hf hf' hg' hfg hp x) (ranked_le hg hg' hf' hgf hp.symm x)

#print axioms ranked_unique
end
end KiwiLean.P6b.Split
