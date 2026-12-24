import KiwiLean.R411.TerminalInterior

/-! # Quadratic Taylor bounds with a Lipschitz first derivative -/
namespace KiwiLean.R411.Terminal
open Set

variable {g v : ℝ → ℝ} {a b d x τ : ℝ}

theorem right_mono (hd : d ∈ Icc a b) (hx : x ∈ Icc a b) (h : d ≤ x)
    (hg : ∀ t, HasDerivAt g (v t) t)
    (hv : ∀ t ∈ Icc a b, d ≤ t → 0 ≤ v t) : g d ≤ g x := by
  have hm : MonotoneOn g (Icc d x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hu := interior_subset ht
    rw [(hg t).deriv]
    exact hv t ⟨hd.1.trans hu.1,hu.2.trans hx.2⟩ hu.1
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem quadratic_right (hd : d ∈ Icc a b) (hx : x ∈ Icc a b) (h : d ≤ x)
    (hg : ∀ t, HasDerivAt g (v t) t)
    (hl : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |v t-v u| ≤ τ*|t-u|) :
    |g x-g d-v d*(x-d)| ≤ τ*(x-d)^2/2 := by
  have hd' (t : ℝ) : HasDerivAt (fun y => g y-v d*(y-d)) (v t-v d) t := by
    simpa using! (hg t).sub (((hasDerivAt_id' t).sub_const d).const_mul (v d))
  have hf (t : ℝ) : HasDerivAt (fun y => τ*(y-d)^2/2) (τ*(t-d)) t := by
    convert ((((hasDerivAt_id' t).sub_const d).pow 2).const_mul τ).div_const 2 using 1
    norm_num
    ring
  have hh (t : ℝ) (ht : t ∈ Icc a b) (ht' : d ≤ t) :
      -τ*(t-d) ≤ v t-v d ∧ v t-v d ≤ τ*(t-d) := by
    have hh := hl t ht d hd
    rwa [abs_of_nonneg (sub_nonneg.mpr ht'),abs_le,←neg_mul] at hh
  have h1 := right_mono hd hx h (fun t => (hf t).add (hd' t))
    (fun t ht ht' => by linarith [(hh t ht ht').1])
  have h2 := right_mono hd hx h (fun t => (hf t).sub (hd' t))
    (fun t ht ht' => by linarith [(hh t ht ht').2])
  simp only [Pi.add_apply,Pi.sub_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem quadratic_remainder (hd : d ∈ Icc a b) (hx : x ∈ Icc a b)
    (hg : ∀ t, HasDerivAt g (v t) t)
    (hl : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |v t-v u| ≤ τ*|t-u|) :
    |g x-g d-v d*(x-d)| ≤ τ*(x-d)^2/2 := by
  rcases le_total d x with h|h
  · exact quadratic_right hd hx h hg hl
  have he (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hf (t : ℝ) : HasDerivAt (fun y => g (-y)) (-v (-t)) t := by
    simpa using! (hg (-t)).comp t (hasDerivAt_id' t).neg
  have hl' (t : ℝ) (ht : t ∈ Icc (-b) (-a)) (s : ℝ) (hs : s ∈ Icc (-b) (-a)) :
      |-v (-t)- -v (-s)| ≤ τ*|t-s| := by
    rw [show -v (-t)- -v (-s) = -(v (-t)-v (-s)) by ring,abs_neg]
    have h := hl _ (he t ht) _ (he s hs)
    rwa [show -t - -s = -(t-s) by ring,abs_neg] at h
  have hh := quadratic_right (d := -d) (x := -x) ⟨neg_le_neg hd.2,neg_le_neg hd.1⟩
    ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩ (neg_le_neg h) hf hl'
  rw [neg_neg,neg_neg,show -x - -d = -(x-d) by ring,neg_mul_neg,neg_sq] at hh
  exact hh

#print axioms quadratic_remainder
end KiwiLean.R411.Terminal
