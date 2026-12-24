import KiwiLean.S0005.Harmonic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! S0005. Recover a complex statistic by averaging observations.
For each fixed residual it suffices that its inner products against
the sequence tend to zero. A second error tending to zero in L² is
allowed. Neither independence nor a uniform decorrelation rate is
needed. -/

namespace KiwiLean.S0005
open MeasureTheory Filter Topology
set_option autoImplicit false

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {X Z : Ω → ℂ}

def Recoverable (μ : Measure Ω) (g : Ω → Y) (X : Ω → ℂ) :=
  ∃ f : Y → ℂ, Measurable f ∧ ∀ᵐ ω ∂μ, f (g ω) = X ω

namespace Recoverable

theorem congr (a : Recoverable μ g X) (eq : X =ᵐ[μ] Z) : Recoverable μ g Z := by
  obtain ⟨f,m,h⟩ := a
  exact ⟨f,m,EventuallyEq.trans h eq⟩

theorem const (a : ℂ) : Recoverable μ g (fun _ => a) :=
  ⟨fun _ => a,measurable_const,Eventually.of_forall fun _ => rfl⟩

theorem add (a : Recoverable μ g X) (b : Recoverable μ g Z) :
    Recoverable μ g (fun ω => X ω + Z ω) := by
  obtain ⟨f,m,h⟩ := a
  obtain ⟨j,l,k⟩ := b
  refine ⟨_,m.add l,?_⟩
  filter_upwards [h,k] with ω u v
  exact congrArg₂ (· + ·) u v

theorem mul (a : Recoverable μ g X) (b : Recoverable μ g Z) :
    Recoverable μ g (fun ω => X ω * Z ω) := by
  obtain ⟨f,m,h⟩ := a
  obtain ⟨j,l,k⟩ := b
  refine ⟨_,m.mul l,?_⟩
  filter_upwards [h,k] with ω u v
  exact congrArg₂ (· * ·) u v

theorem limit {f : ℕ → Ω → ℂ} (seen : ∀ i, Recoverable μ g (f i))
    (lim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (X ω))) : Recoverable μ g X := by
  choose h m eq using seen
  have re := Measurable.limsup (fun i => Complex.continuous_re.measurable.comp (m i))
  have im := Measurable.limsup (fun i => Complex.continuous_im.measurable.comp (m i))
  refine ⟨_,(Complex.measurable_ofReal.comp re).add
    ((Complex.measurable_ofReal.comp im).mul (measurable_const (a := Complex.I))),?_⟩
  filter_upwards [ae_all_iff.mpr eq,lim] with ω e u
  have t : Tendsto (fun i => h i (g ω)) atTop (𝓝 (X ω)) :=
    u.congr (fun i => (e i).symm)
  change (limsup (Complex.re ∘ fun i => h i (g ω)) atTop : ℝ) +
    (limsup (Complex.im ∘ fun i => h i (g ω)) atTop : ℝ) * Complex.I = X ω
  rw [(Complex.continuous_re.continuousAt.tendsto.comp t).limsup_eq,
    (Complex.continuous_im.continuousAt.tendsto.comp t).limsup_eq,Complex.re_add_im]

private theorem mean_small {R : ℕ → Lp ℂ 2 μ} {C : ℝ}
    (bound : ∀ i, ‖R i‖ ^ 2 ≤ i * C) :
    Tendsto (fun i : ℕ => (i : ℂ)⁻¹ • R i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have small : Tendsto (fun i : ℕ => ‖(i : ℂ)⁻¹ • R i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_gt_atTop 0] with i hi
    have pos : 0 < (i : ℝ) := by exact_mod_cast hi
    rw [norm_smul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    convert bound i using 1
    field_simp
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp small)

theorem average (R E : ℕ → Lp ℂ 2 μ) (C : ℝ)
    (bound : ∀ i, ‖R i‖ ^ 2 ≤ C)
    (cross : ∀ i, Tendsto (fun j => inner ℂ (R i) (R j)) atTop (𝓝 0))
    (small : Tendsto E atTop (𝓝 0))
    (seen : ∀ i, Recoverable μ g (fun ω => X ω + R i ω + E i ω)) : Recoverable μ g X := by
  have partials (n : ℕ) : ∃ r e : Lp ℂ 2 μ, ‖r‖ ^ 2 ≤ n * (C + 2) ∧ ‖e‖ < 1 ∧
      Tendsto (fun j => inner ℂ r (R j)) atTop (𝓝 0) ∧
      Recoverable μ g (fun ω => n * X ω + r ω + e ω) := by
    induction n with
    | zero =>
      refine ⟨0,0,by simp,by simp,by simp,?_⟩
      apply (const 0).congr
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω h
      rw [h,Pi.zero_apply]; simp
    | succ n ih =>
      obtain ⟨r,e,a,b,c,d⟩ := ih
      have fresh := (tendsto_zero_iff_norm_tendsto_zero.mp c).eventually
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
      have tiny := (tendsto_zero_iff_norm_tendsto_zero.mp small).eventually
        (gt_mem_nhds (sub_pos.mpr b))
      obtain ⟨j,hj,hj'⟩ := (fresh.and tiny).exists
      refine ⟨r + R j,e + E j,?_,(norm_add_le ..).trans_lt (by linarith),?_,?_⟩
      · rw [norm_add_sq (𝕜 := ℂ),Nat.cast_succ]
        have re := Complex.re_le_norm (inner ℂ r (R j))
        change (inner ℂ r (R j)).re ≤ _ at re
        change ‖inner ℂ r (R j)‖ < 1 at hj
        change ‖r‖ ^ 2 + 2 * (inner ℂ r (R j)).re + _ ≤ _
        linarith [bound j]
      · simpa only [inner_add_left,add_zero] using c.add (cross j)
      apply (d.add (seen j)).congr
      filter_upwards [Lp.coeFn_add r (R j), Lp.coeFn_add e (E j)] with ω u v
      rw [u,v,Pi.add_apply,Pi.add_apply,Nat.cast_succ]
      ring
  choose r e bound' tiny _ obs using partials
  let f (n : ℕ) := (n : ℂ)⁻¹ • r n + (n : ℂ)⁻¹ • e n
  have eSmall : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • e n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    filter_upwards with n
    rw [norm_smul,norm_inv,Complex.norm_natCast,one_div]
    exact mul_le_of_le_one_right (by positivity) (tiny n).le
  have close : Tendsto f atTop (𝓝 0) := by
    simpa only [add_zero] using (mean_small bound').add eSmall
  obtain ⟨ns,mono,ae⟩ := (tendstoInMeasure_of_tendsto_Lp close).exists_seq_tendsto_ae
  apply limit (f := fun i ω => X ω + f (ns (i+1)) ω)
  · intro i
    let n := ns (i+1)
    have pos : n ≠ 0 := (Nat.zero_lt_succ i).trans_le (mono.id_le (i+1)) |>.ne'
    have nz : (n : ℂ) ≠ 0 := by exact_mod_cast pos
    apply ((const (n : ℂ)⁻¹).mul (obs n)).congr
    filter_upwards [Lp.coeFn_add ((n : ℂ)⁻¹ • r n) ((n : ℂ)⁻¹ • e n),
      Lp.coeFn_smul (n : ℂ)⁻¹ (r n), Lp.coeFn_smul (n : ℂ)⁻¹ (e n)] with ω a b c
    change _ = X ω + ((n : ℂ)⁻¹ • r n + (n : ℂ)⁻¹ • e n) ω
    rw [a,Pi.add_apply,b,c,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  filter_upwards [ae,Lp.coeFn_zero ℂ 2 μ] with ω h z
  rw [z,Pi.zero_apply] at h
  simpa only [add_zero,Function.comp_def] using (tendsto_const_nhds (x := X ω)).add
    (h.comp (tendsto_add_atTop_nat 1))

end Recoverable
#print axioms Recoverable.average
end KiwiLean.S0005
