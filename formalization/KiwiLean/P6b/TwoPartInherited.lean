import KiwiLean.P6b.TwoPartSlice
import KiwiLean.P6b.ScaledProjection

/-! Regularity is inherited when a bounded number of selected endpoints
are removed. Cross-miss control supplies the required links directly. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {W X I J : Type} [Fintype W] [Fintype X] [Fintype I]

structure Regular (B : SimpleGraph X) (f : X → J) (v : J → ℝ) (d x : ℝ) : Prop where
  mass : ∀ j, |partMass f j-v j| ≤ x
  miss : ∀ u, ((crossMiss B f u).card:ℝ) ≤ d * Fintype.card X
  edits : (mismatch B.Adj (fun u w ↦ f u ≠ f w):ℝ) ≤ x^2 * (Fintype.card X:ℝ)^2

theorem inherited_core [DecidableEq X] [DecidableEq W] [DecidableEq I] [Nonempty W]
    (B : SimpleGraph X) (f : X → J) (v : J → ℝ) (u : W ⊕ I ≃ X)
    {x d δ S : ℝ} (hx : 0 < x) (hd : 0 < d) (hδ : 4*x ≤ δ)
    (hc : Fintype.card X ≤ 2*Fintype.card W)
    (hk : (Fintype.card I:ℝ)*(1+|S|) ≤ x*Fintype.card X)
    (hr : Regular B f v (d/2) x)
    (hv : Real.exp ((Fintype.card X:ℝ)*(S-x)) ≤ gridVolume B) :
    Regular (B.comap (baseMap u)) (f ∘ baseMap u) v d δ ∧
    Real.exp ((Fintype.card W:ℝ)*(S-δ)) ≤ gridVolume (B.comap (baseMap u)) := by
  let n := Fintype.card X
  let w := Fintype.card W
  let k := Fintype.card I
  have he : (n:ℝ) = (w:ℝ) + k := by exact_mod_cast (restored_card u).symm
  have hw : (0:ℝ) < w := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0:ℝ) < n := by rw [he]; positivity
  have hc' : (n:ℝ) ≤ 2*(w:ℝ) := by exact_mod_cast hc
  have hk' : (k:ℝ) ≤ x*n :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (abs_nonneg S))).trans hk
  have hdx : 2*x*n ≤ δ*w := by
    linarith only [mul_le_mul_of_nonneg_left hc' hx.le,
      mul_le_mul_of_nonneg_right hδ hw.le]
  constructor
  · constructor
    · intro j
      have h := induced_partMass (baseMap u) f k (restored_card u).symm j
      have H := h.trans ((div_le_iff₀ hn).mpr hk')
      have H' := abs_sub_le (partMass (f ∘ baseMap u) j) (partMass f j) (v j)
      exact H'.trans ((add_le_add H (hr.mass j)).trans (by linarith))
    · intro z
      have H : (crossMiss (B.comap (baseMap u)) (f ∘ baseMap u) z).card ≤
          (crossMiss B f (baseMap u z)).card := by
        apply card_le_card_of_injOn (baseMap u) _ (baseMap u).injective.injOn
        intro y hy
        change y ∈ crossMiss (B.comap (baseMap u)) (f ∘ baseMap u) z at hy
        have hbad := mem_crossMiss.mp hy
        exact mem_crossMiss.mpr hbad
      refine (Nat.cast_le.mpr H).trans ((hr.miss _).trans ?_)
      change d/2*n ≤ d*w
      linarith only [mul_le_mul_of_nonneg_left hc' hd.le]
    · refine (Nat.cast_le.mpr (induced_mismatch_le B (baseMap u) f)).trans (hr.edits.trans ?_)
      rw [← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((show x*(n:ℝ) ≤ 2*x*n by nlinarith).trans hdx) 2
  · refine (le_trans ?_ hv).trans (Fibers.projected_le B u)
    rw [Real.exp_le_exp]
    have hS : -(k:ℝ)*S ≤ k*|S| := by
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs S) (Nat.cast_nonneg _)
    change (k:ℝ)*(1+|S|) ≤ x*n at hk
    change (w:ℝ)*(S-δ) ≤ (n:ℝ)*(S-x)
    linarith only [hk,hdx,hS,Nat.cast_nonneg (α := ℝ) k,congrArg (fun z : ℝ ↦ z*S) he]

omit [Fintype I] in
theorem endpoint_links [DecidableEq X] [DecidableEq W] [Nonempty W]
    (B : SimpleGraph X) (f : X → J) (v : J → ℝ) (u : W ⊕ I ≃ X)
    {b d δ : ℝ} (hv : ∀ j, b ≤ v j) (hd : 0 < d) (hdb : d ≤ b/4)
    (hδ : δ ≤ b/2) (hc : Fintype.card X ≤ 2*Fintype.card W)
    (hmiss : ∀ z, ((crossMiss B f z).card:ℝ) ≤ d/2 * Fintype.card X)
    (hm : ∀ j, |partMass (f ∘ baseMap u) j - v j| ≤ δ)
    (k : I → J) (hk : ∀ i, f (returned u i) ≠ k i) :
    ∃ R : I → Finset W, (∀ i, ∀ w ∈ R i, (f ∘ baseMap u) w = k i) ∧
      (∀ i, b/4 * Fintype.card W ≤ ((R i).card:ℝ)) ∧
      (∀ i, ∀ w ∈ R i, B.Adj (returned u i) (baseMap u w)) := by
  let P := fun i ↦ colorPart (f ∘ baseMap u) (k i)
  let Z := fun i ↦ backset (baseMap u) (crossMiss B f (returned u i))
  refine ⟨fun i ↦ P i \ Z i,?_,?_,?_⟩
  · intro i w hw
    exact (mem_filter.mp (mem_sdiff.mp hw).1).2
  · intro i
    have hc' : (Fintype.card X:ℝ) ≤ 2*(Fintype.card W:ℝ) := by exact_mod_cast hc
    have hw : (0:ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
    have h₁ : b/2 * Fintype.card W ≤ ((P i).card:ℝ) :=
      (le_div_iff₀ hw).mp (show b/2 ≤ partMass (f ∘ baseMap u) (k i) by
        linarith only [hδ,hv (k i),(abs_le.mp (hm (k i))).1])
    have h₂ : ((Z i).card:ℝ) ≤ b/4 * Fintype.card W := by
      refine (Nat.cast_le.mpr (backset_card_le (baseMap u) (crossMiss B f (returned u i)))).trans
        ((hmiss (returned u i)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hc' hd.le,
        mul_le_mul_of_nonneg_right hdb hw.le]
    have h₃ : ((P i).card:ℝ) ≤ ((P i \ Z i).card:ℝ) + (Z i).card := by
      exact_mod_cast (show (P i).card ≤ (P i \ Z i).card + (Z i).card from
        card_le_card_sdiff_add_card)
    linarith only [h₁,h₂,h₃]
  · intro i w hw
    obtain ⟨hp,hz⟩ := mem_sdiff.mp hw
    have hcol : f (baseMap u w) = k i := (mem_filter.mp hp).2
    by_contra ha
    exact hz (mem_backset.mpr (mem_crossMiss.mpr ⟨by rw [hcol]; exact hk i,ha⟩))

#print axioms inherited_core
#print axioms endpoint_links
end
end KiwiLean.P6b.TwoPart
