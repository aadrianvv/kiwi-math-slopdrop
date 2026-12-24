import KiwiLean.S0005.AxisObserve

/-! # Removing the angular variance weight

The only zeros of 1-x² are the poles. Regularized division followed by
dominated convergence suffices when the occupation gives them no mass. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set Fold Filter Topology MeasureTheory
set_option autoImplicit false

theorem belt_nonneg (x : Segment) : 0 ≤ weight x := by
  have h : |(x:ℝ)| ≤ 1 := abs_le.mpr x.property
  have t := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at t
  exact sub_nonneg.mpr t

def belt : C(Segment,ℂ) := ⟨fun x => (weight x:ℂ),by unfold weight; fun_prop⟩

def smooth (n : ℕ) (x : Segment) : ℝ := weight x + 1 / ((n:ℝ)+1)

theorem smooth_pos (n : ℕ) (x : Segment) : 0 < smooth n x :=
  add_pos_of_nonneg_of_pos (belt_nonneg x) (by positivity)

def divide (f : C(Segment,ℂ)) (n : ℕ) : C(Segment,ℂ) :=
  ⟨fun x => f x / (smooth n x:ℂ),f.continuous.div (by unfold smooth weight; fun_prop)
    (fun x => by exact_mod_cast (smooth_pos n x).ne')⟩

theorem belt_bound (f : C(Segment,ℂ)) (n : ℕ) (x : Segment) :
    ‖belt x * divide f n x‖ ≤ ‖f‖ := by
  change ‖(weight x:ℂ) * (f x / (smooth n x:ℂ))‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (belt_nonneg x),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (smooth_pos n x),← mul_div_assoc,
    div_le_iff₀ (smooth_pos n x),mul_comm]
  exact mul_le_mul (f.norm_coe_le_norm _) (le_add_of_nonneg_right (by positivity))
    (belt_nonneg x) (norm_nonneg _)

theorem belt_limit (f : C(Segment,ℂ)) (x : Segment) (h : weight x ≠ 0) :
    Tendsto (fun n => belt x * divide f n x) atTop (𝓝 (f x)) := by
  have t : Tendsto (fun n => smooth n x) atTop (𝓝 (weight x)) := by
    simpa [smooth] using
      (tendsto_const_nhds (x := weight x)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ne : (weight x:ℂ) ≠ 0 := by exact_mod_cast h
  have e : (weight x:ℂ)*(f x / (weight x:ℂ)) = f x := by field_simp
  have a := (tendsto_const_nhds (x := (weight x:ℂ))).mul
    ((tendsto_const_nhds (x := f x)).div (Complex.continuous_ofReal.continuousAt.tendsto.comp t) ne)
  rw [e] at a
  exact a

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {x : ℝ → Ω → Segment} {z : ℝ → Ω → ℂ}

theorem unweight (mz : ∀ᵐ ω ∂μ, Integrable (fun t => z t ω) time)
    (mx : ∀ ω, Measurable (fun t => x t ω))
    (hx : ∀ᵐ ω ∂μ, ∀ᵐ t ∂time, weight (x t ω) ≠ 0)
    (base : ∀ k, seen μ g (fun t ω => z t ω * belt (x t ω)) x (character k))
    (f : C(Segment,ℂ)) : seen μ g z x f := by
  have b := see_continuous (z := fun t ω => z t ω * belt (x t ω))
    (mz.mono fun ω m => integrable_test m (mx ω) belt) mx base
  apply Recoverable.limit (f := fun n ω =>
    ∫ t, z t ω * belt (x t ω) * divide f n (x t ω) ∂time) (fun n => b (divide f n))
  filter_upwards [mz,hx] with ω m h
  simp only [mul_assoc]
  apply tendsto_integral_of_dominated_convergence (fun t => ‖z t ω‖ * ‖f‖)
  · exact fun n => (integrable_test m (mx ω) (belt * divide f n)).aestronglyMeasurable
  · exact m.norm.mul_const _
  · intro n
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (belt_bound f n _) (norm_nonneg _)
  filter_upwards [h] with t ht
  exact tendsto_const_nhds.mul (belt_limit f _ ht)

#print axioms unweight
end KiwiLean.S0005.Axis
