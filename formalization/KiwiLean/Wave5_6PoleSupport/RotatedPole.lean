module

public import KiwiLean.Wave5_6PoleSupport.PringsheimPole
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
namespace KiwiLean.Wave5_6

/-- An affine analytic term and nonzero rotation/scaling cannot conceal
the pole forced by a nonnegative coefficient series. -/
theorem meromorphic_pole_on_ray (a : ℕ → ℝ≥0) (R : ℝ≥0)
    (hR : (ofScalars ℝ (fun n => (a n:ℝ))).radius = R) (hRPos : 0 < R)
    (F : ℂ → ℂ) (ζ scale lin offset : ℂ) (hζ : ζ ≠ 0) (hs : scale ≠ 0)
    (hF : MeromorphicAt F (ζ*((R:ℝ):ℂ)))
    (hAgree : ∀ t : ℝ, 0 < t → t < R →
      (((scale⁻¹)*(F (ζ*(t:ℂ))+(lin*(t:ℂ)+offset)))).re =
        (ofScalars ℝ (fun n => (a n:ℝ))).sum t) :
    meromorphicOrderAt F (ζ*((R:ℝ):ℂ)) < 0 := by
  let x : ℂ := (R:ℝ)
  let g (z : ℂ) := ζ*z
  let B (z : ℂ) := lin*z+offset
  let U := F ∘ g + B
  let V := scale⁻¹ • U
  have hg : AnalyticAt ℂ g x := by unfold g; fun_prop
  have hg' : deriv g x ≠ 0 := by
    unfold g
    simpa using hζ
  have hB : AnalyticAt ℂ B x := by unfold B; fun_prop
  have hF' : MeromorphicAt F (g x) := hF
  have hC : MeromorphicAt (F ∘ g) x := hF'.comp_analyticAt hg
  have hU : MeromorphicAt U x := hC.add hB.meromorphicAt
  have hV : MeromorphicAt V x := hU.const_smul _
  have hPole := meromorphic_pringsheim_pole a R hR hRPos V hV hAgree
  change meromorphicOrderAt V x < 0 at hPole
  rw [show V = scale⁻¹ • U by rfl,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (inv_ne_zero hs)] at hPole
  have HL := meromorphicOrderAt_add hC hB.meromorphicAt
  have H := meromorphicOrderAt_comp_of_deriv_ne_zero (f := F) hg hg'
  rw [H] at HL
  by_contra! hNot
  have Hmin := le_min (show 0 ≤ meromorphicOrderAt F (g x) from hNot)
    hB.meromorphicOrderAt_nonneg
  exact (not_le_of_gt hPole) (Hmin.trans HL)

#print axioms meromorphic_pole_on_ray
end KiwiLean.Wave5_6
