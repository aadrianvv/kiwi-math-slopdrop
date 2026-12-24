import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A signed power remainder for the second-order differential comparison.
It replaces the infinite signed spectral series in the complementary case. -/
namespace KiwiLean.P4b
open Set
noncomputable section

def powerRemainder (p y : ℝ) : ℝ :=
  2*(1+p)*y - 3 + (3+(p-2)*y)*(1-y)^p - p*(1+p)/2*y^2

private def psi (p y : ℝ) : ℝ := 2 - (2+(p-2)*y)*(1-y)^(p-1) - p*y
private def chi (p y : ℝ) : ℝ := (1+(p-2)*y)*(1-y)^(p-2) - 1

variable {p y : ℝ}

private theorem lower (q : ℝ) (hy : y < 1) :
    (1-y)^q = (1-y)^(q-1)*(1-y) := by
  rw [← Real.rpow_add_one (sub_pos.mpr hy).ne', sub_add_cancel]

private theorem dchi (hy : y < 1) :
    HasDerivAt (chi p) ((2-p)*(p-1)*y*(1-y)^(p-3)) y := by
  have h := hasDerivAt_id' y
  have ht := ((h.const_mul (p-2)).const_add 1).mul
    ((h.const_sub 1).rpow_const (p := p-2) (.inl (sub_pos.mpr hy).ne'))
  refine (ht.sub_const 1).congr_deriv ?_
  rw [lower (p-2) hy, show p-2-1=p-3 by ring]
  ring

private theorem dpsi (hy : y < 1) :
    HasDerivAt (psi p) (p * chi p y) y := by
  have h := hasDerivAt_id' y
  have ht := ((h.const_mul (p-2)).const_add 2).mul
    ((h.const_sub 1).rpow_const (p := p-1) (.inl (sub_pos.mpr hy).ne'))
  refine ((ht.const_sub 2).sub (h.const_mul p)).congr_deriv ?_
  unfold chi
  rw [lower (p-1) hy, show p-1-1=p-2 by ring]
  ring

private theorem drem (hy : y < 1) :
    HasDerivAt (powerRemainder p) ((1+p) * psi p y) y := by
  have h := hasDerivAt_id' y
  have ht := ((h.const_mul (p-2)).const_add 3).mul
    ((h.const_sub 1).rpow_const (p := p) (.inl (sub_pos.mpr hy).ne'))
  refine ((((h.const_mul (2*(1+p))).sub_const 3).add ht).sub
    ((h.pow 2).const_mul (p*(1+p)/2))).congr_deriv ?_
  unfold psi
  rw [lower p hy]
  ring

private theorem integrate_sign {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, x < 1 → HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ (p-1)*g x) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    0 ≤ (p-1)*f u := by
  have hs (x) (hx : x ∈ Ico (0:ℝ) 1) :
      HasDerivAt (fun z ↦ (p-1)*f z) ((p-1)*g x) x := (hd x hx.2).const_mul _
  have hm := monotoneOn_of_deriv_nonneg (convex_Ico (0:ℝ) 1)
    (fun x hx ↦ (hs x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hs x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg x (interior_subset hx)).trans (hs x (interior_subset hx)).deriv.ge)
  simpa only [h0, mul_zero] using hm (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) hu hu.1

theorem powerRemainder_sign (hp : 0 < p) (hp' : p < 2) (hy : y ∈ Ico (0:ℝ) 1) :
    0 ≤ (p-1) * powerRemainder p y := by
  refine integrate_sign (by simp [powerRemainder]) (fun x hx ↦ drem hx) ?_ hy
  intro x hx
  rw [mul_left_comm]
  refine mul_nonneg (by positivity) (integrate_sign (by simp [psi]) (fun t ht ↦ dpsi ht) ?_ hx)
  intro t ht
  rw [mul_left_comm]
  refine mul_nonneg hp.le (integrate_sign (by simp [chi]) (fun r hr ↦ dchi hr) ?_ ht)
  intro r hr
  have he : 0 ≤ r := hr.1
  have hr' : 0 < 1-r := sub_pos.mpr hr.2
  rw [show (p-1)*((2-p)*(p-1)*r*(1-r)^(p-3)) =
    (2-p)*(p-1)^2*r*(1-r)^(p-3) by ring]
  have := sub_pos.mpr hp'
  positivity

#print axioms powerRemainder_sign
end
end KiwiLean.P4b
