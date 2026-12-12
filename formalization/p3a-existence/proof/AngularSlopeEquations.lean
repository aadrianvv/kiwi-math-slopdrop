import RadialShiftErrors
namespace KiwiLean.P3a
open Polynomial Filter
open scoped BigOperators Topology

/-- The clamped phase profiles satisfy the reduced product equations
asymptotically after the exact logarithmic translations. -/
theorem angular_sum_slope {J : Type*} [Fintype J] (w : J→ℕ) (hw : ∀ i,0<w i)
    (H : ℂ→ℂ) (R : ℂ[X]) (hR : R≠0)
    (hnz : ∀ z, ‖z‖<1 → H z≠0)
    (hprod : ∀ z, ‖z‖<1 → (1-z)*∏ i,H (z^w i) = R.eval z)
    (T M : ℝ) (hT : 1≤T) (hM : 0≤M)
    {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hb : ∀ i x, ‖clampedAngularLog H (ζ^w i) T x‖≤M) :
    Tendsto (fun x : ℝ => ∑ i,clampedAngularLog H (ζ^w i) T (x-Real.log (w i:ℝ)))
      atTop (𝓝 ((R.rootMultiplicity ζ:ℝ)-(if ζ=1 then 1 else 0))) := by
  classical
  let b (i : J) := Real.log (w i : ℝ)
  let f (i : J) := clampedAngularLog H (ζ^w i) T
  have Hlim := (radial_one_sub_log_slope hζ).sub (radial_polynomial_log_slope R hR hζ)
  have he : (if ζ=1 then (-1:ℝ) else 0) - (-(R.rootMultiplicity ζ:ℝ)) =
      (R.rootMultiplicity ζ:ℝ) - (if ζ=1 then 1 else 0) := by
    split_ifs <;> ring
  rw [he] at Hlim
  apply tendsto_remove_radial_shift_denominator f b M _ hM hb
  apply Hlim.congr'
  have ht (i : J) : ∀ᶠ x in atTop, T≤x-b i :=
    (eventually_ge_atTop (T+b i)).mono fun x hx => by linarith
  have hh : ∀ᶠ x in atTop, ∀ i, T≤x-b i := eventually_all.mpr ht
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with x hx hx1
  let z := radialPoint ζ x
  have hz : ‖z‖<1 := (radialPoint_norm hζ _).trans_lt (radialParameter_lt_one _)
  have hpos : 0<x := by linarith
  have hzi (i : J) : ‖z^w i‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (hw i).ne'
  have hprod0 : (∏ i,‖H (z^w i)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr (hnz _ (hzi i)))
  have hz1 : ‖1-z‖≠0 := by
    intro he
    have H := (sub_eq_zero.mp (norm_eq_zero.mp he)).symm
    rw [H,norm_one] at hz
    exact (lt_irrefl _) hz
  have hLog := congrArg (fun v : ℂ => Real.log ‖v‖) (hprod z hz)
  rw [norm_mul,norm_prod,Real.log_mul hz1 hprod0,Real.log_prod
    (fun i _ => norm_ne_zero_iff.mpr (hnz _ (hzi i)))] at hLog
  have ht' (i : J) : f i (x-b i) * ((x-b i)/x) = -Real.log ‖H (z^w i)‖/x := by
    dsimp only [f,clampedAngularLog]
    rw [max_eq_left (hx i),← show z^w i = radialPoint (ζ^w i) (x-b i) from radialPoint_pow ζ x (hw i).ne']
    have E : x-b i ≠ 0 := (zero_lt_one.trans_le (hT.trans (hx i))).ne'
    field_simp
  simp_rw [ht']
  rw [← Finset.sum_div,Finset.sum_neg_distrib,← sub_div]
  congr 1
  linarith

#print axioms angular_sum_slope
end KiwiLean.P3a
