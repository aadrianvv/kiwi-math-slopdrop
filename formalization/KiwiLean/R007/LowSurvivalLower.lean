import KiwiLean.R007.FullCuts

/-! # Unconditional lower price on all low cuts, uniform in temperature

The factor exp(-2t) pays for both missing ranges together; its effect on
the exponent per unit length is arbitrarily small for large N.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

def buffer (M : ℝ) (N m : ℕ) :=
  M * √((2:ℝ)^span N m) * exp (-3*time m/4)/2

theorem buffer_bounds {M : ℝ} (hM : 0 < M) (N m : ℕ)
    (ht : 8 ≤ time m) :
    M ≤ buffer M N m ∧ buffer M N m ≤ M * √((2:ℝ)^span N m) ∧
    2*buffer M N m = inset (time m)*M*√(stop N m:ℝ) := by
  have hp := time_nonneg m
  unfold buffer
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc,span_eq,sqrt_eq_rpow,←exp_mul,←exp_add,le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((show (2:ℝ) ≤
      ((N:ℝ)+2)*time m*(1/2)+ -3*time m/4+1 by nlinarith [Nat.cast_nonneg (α:=ℝ) N]).trans
        (add_one_le_exp _)) hM.le
  · rw [div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith)).trans (by norm_num))
      (by positivity)
  rw [span_eq,stop_eq,sqrt_eq_rpow,sqrt_eq_rpow,←exp_mul,←exp_mul,inset,
    mul_assoc M,mul_comm (exp _) M,mul_assoc M,←exp_add,←exp_add]
  ring_nf

theorem extend_price {N m : ℕ} (ht : 8 ≤ time m)
    {M : ℝ} (hM : 0 < M) (hd : (2:ℝ)^span N m ≤ M) :
    let μ := pairLaw (boltzTilt M hM) (2^span N m)
    μ.real (bufferedCuts M (inset (time m)) (2^span N m) (2^m) (stop N m)) *
      (exp (-2*time m)/102400) ≤ μ.real (fullCuts (2^span N m) (buffer M N m)) := by
  intro μ
  have hp := time_nonneg m
  have hK : 0 < (2:ℕ)^m := by positivity
  have h := cuts N m
  have hlo : 4 ≤ M := by
    apply le_trans _ hd
    rw [span_eq]
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) N]) (add_one_le_exp _)
  let x := M*√((2:ℝ)^m)*exp (-5*time m/4)/2
  have hx : 2 ≤ x := by
    unfold x
    rw [mul_assoc,le_div_iff₀ (by norm_num)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity))
    rw [span_eq,←exp_time,sqrt_eq_rpow,←exp_mul,←exp_add,←exp_add]
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) N]) (add_one_le_exp _)
  have hx' : x ≤ M*√((2:ℝ)^m) := by
    unfold x
    rw [div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith)).trans (by norm_num))
      (by positivity)
  have he : 2*x*(2:ℝ)^m = inset (time m)*M*√((2:ℝ)^m) := by
    rw [show 2*x = M*√((2:ℝ)^m)*exp (-5*time m/4) by unfold x; ring,
      mul_assoc _ (exp _),←exp_time,←exp_add,inset]
    ring_nf
  obtain ⟨hy,hy',hl⟩ := buffer_bounds hM N m ht
  have h1 := full_price (x:=x) (y:=buffer M N m) (η:=inset (time m)) hM hK h.1 h.2
    hx (by push_cast; exact hx') (by push_cast; exact he.le)
    (by push_cast; exact hd.trans hy) (by linarith) (by push_cast; exact hy') hl.le
  apply le_trans _ h1
  apply le_of_eq
  push_cast
  unfold x buffer
  rw [mul_assoc _ (_ / _) (_ / _)]
  congr 1
  rw [show -2*time m = -5*time m/4 + -3*time m/4 by ring,exp_add]
  field_simp
  ring

theorem all_low_lower {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, ∀ hM : 0 < M, (2:ℝ)^span N m ≤ M →
      exp (-((E*N+2)*time m))/204800 ≤
        (pairLaw (boltzTilt M hM) (2^span N m)).real
          (fullCuts (2^span N m) (buffer M N m)) := by
  filter_upwards [central_buffered hθ hD pref he hN,
    time_large.eventually (eventually_ge_atTop (8:ℝ))] with m hm ht
  intro M hM hd
  apply le_trans _ (extend_price ht hM hd)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm M hM hd) (by positivity))
  rw [show -((E*N+2)*time m) = -(E*N*time m)+ -2*time m by ring,exp_add]
  exact le_of_eq (by ring)

#print axioms all_low_lower
end KiwiLean.R007.Switch.Low.Rate
