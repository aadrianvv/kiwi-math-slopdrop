import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp Wirtinger for arbitrary real absolutely continuous profiles of finite
Dirichlet energy, not just finite Fourier sums. Projection off the constant and
first modes also yields a quantitative 5/3 spectral gap. -/

namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Filter
open scoped Interval Topology

abbrev period : ℝ := 2*π
private lemma period_pos : (0:ℝ)<period := by positivity
abbrev dμ : Measure ℝ := volume.restrict (Ioc 0 period)

def coeff (f : ℝ→ℝ) (n : ℤ) := fourierCoeffOn period_pos (fun x ↦ (f x:ℂ)) n

def cosine (f : ℝ→ℝ) (n : ℤ) :=
  ∫ x in (0:ℝ)..period, Real.cos ((n:ℝ)*x)*f x
def sine (f : ℝ→ℝ) (n : ℤ) :=
  ∫ x in (0:ℝ)..period, Real.sin ((n:ℝ)*x)*f x

private lemma ofReal_int {f : ℝ→ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x:ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp h.1,Complex.ofRealCLM.integrable_comp h.2⟩

theorem coeff_pair {f : ℝ→ℝ} (hi : IntervalIntegrable f volume 0 period) (n : ℤ) :
    coeff f n=(1/period:ℝ) • ((cosine f n:ℂ)-(sine f n:ℂ)*Complex.I) := by
  have K (x : ℝ) :
      fourier (-n) (x:AddCircle period)=
        Real.cos ((n:ℝ)*x)-(Real.sin ((n:ℝ)*x):ℂ)*Complex.I := by
    rw [fourier_coe_apply]
    have p : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have e : (2*(π:ℂ)*Complex.I*((-n:ℤ):ℂ)*x)/(period:ℝ)=
        ((-((n:ℝ)*x):ℝ):ℂ)*Complex.I := by
      push_cast
      field_simp [p]
    rw [e,Complex.exp_ofReal_mul_I]
    simp [sub_eq_add_neg]
  have c := ofReal_int (hi.continuousOn_mul (g:=fun x : ℝ ↦ Real.cos ((n:ℝ)*x)) (by fun_prop))
  have s := ofReal_int (hi.continuousOn_mul (g:=fun x : ℝ ↦ Real.sin ((n:ℝ)*x)) (by fun_prop))
  rw [coeff,fourierCoeffOn_eq_integral]
  simp only [sub_zero]
  congr 1
  calc
    _ = ∫ x in (0:ℝ)..period, ((Real.cos ((n:ℝ)*x)*f x:ℝ):ℂ) -
        ((Real.sin ((n:ℝ)*x)*f x:ℝ):ℂ)*Complex.I := by
      apply intervalIntegral.integral_congr
      intro x _
      have K' := K x
      rw [fourier_coe_apply] at K'
      simp only [fourier_coe_apply,smul_eq_mul,Complex.ofReal_mul]
      simp only [sub_zero]
      rw [K'];ring
    _ = _ := by
      rw [intervalIntegral.integral_sub c (s.mul_const _),intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
      rfl

/-- Integration by parts with the actual weak derivative; periodicity is
needed only at the two endpoints. -/
theorem coeff_deriv {f : ℝ→ℝ} (hf : AbsolutelyContinuousOnInterval f 0 period)
    (per : f period=f 0) (n : ℤ) :
    coeff (deriv f) n=Complex.I*(n:ℂ)*coeff f n := by
  let c (x : ℝ) := Real.cos ((n:ℝ)*x)
  let s (x : ℝ) := Real.sin ((n:ℝ)*x)
  have hc : AbsolutelyContinuousOnInterval c 0 period :=
    (show ContDiffOn ℝ 1 c (uIcc 0 period) by dsimp [c]; fun_prop).absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval s 0 period :=
    (show ContDiffOn ℝ 1 s (uIcc 0 period) by dsimp [s]; fun_prop).absolutelyContinuousOnInterval
  have dx (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (n:ℝ)*x) n t := by simpa using (hasDerivAt_id t).const_mul (n:ℝ)
  have dc (t : ℝ) : deriv c t= -(n:ℝ)*s t := by
    have z := (dx t).cos.deriv
    dsimp [c,s]; rw [z]; ring
  have ds (t : ℝ) : deriv s t=(n:ℝ)*c t := by
    have z := (dx t).sin.deriv
    dsimp [c,s]; rw [z]; ring
  have ct : c period=1 := Real.cos_int_mul_two_pi n
  have st : s period=0 := by
    dsimp [s,period];rw [show (n:ℝ)*(2*π)=((2*n:ℤ):ℝ)*π by push_cast;ring];exact Real.sin_int_mul_pi _
  have c0 : c 0=1 := by simp [c]
  have s0 : s 0=0 := by simp [s]
  have Bc : cosine (deriv f) n=(n:ℝ)*sine f n := by
    change (∫ x in (0:ℝ)..period,c x*deriv f x)=(n:ℝ)*∫ x in (0:ℝ)..period,s x*f x
    rw [hc.integral_mul_deriv_eq_deriv_mul hf,ct,c0,per]
    simp_rw [dc,mul_assoc]
    rw [intervalIntegral.integral_const_mul];ring
  have Bs : sine (deriv f) n= -(n:ℝ)*cosine f n := by
    change (∫ x in (0:ℝ)..period,s x*deriv f x)= -(n:ℝ)*∫ x in (0:ℝ)..period,c x*f x
    rw [hs.integral_mul_deriv_eq_deriv_mul hf,st,s0]
    simp_rw [ds,mul_assoc]
    rw [intervalIntegral.integral_const_mul];ring
  rw [coeff_pair hf.intervalIntegrable_deriv,coeff_pair hf.continuousOn.intervalIntegrable,Bc,Bs]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination (1/period:ℝ)*(n:ℂ)*(sine f n:ℂ)*Complex.I_sq

theorem hL2_of_ac {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period) : MemLp f 2 dμ := by
  obtain ⟨C,hC⟩ := h.exists_bound
  apply MemLp.of_bound h.continuousOn.intervalIntegrable.1.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 period) measurableSet_Ioc] with x hx
  exact hC x (by rw [uIcc_of_le period_pos.le];exact ⟨hx.1.le,hx.2⟩)

private lemma parseval {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    HasSum (fun n : ℤ ↦ ‖coeff f n‖^2) (period⁻¹*(∫ x in (0:ℝ)..period,f x^2)) := by
  have hc : MemLp (fun x ↦ (f x:ℂ)) 2 dμ := Complex.ofRealCLM.lipschitzWith.comp_memLp (by simp) h
  simpa only [coeff,sub_zero,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    hasSum_sq_fourierCoeffOn period_pos hc

/-- Sharp spectral estimate on the actual AC coordinate, with no truncation
of f and no assumption on a Fourier expansion of its derivative. -/
theorem spectral_gap {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (per : f period=f 0) (k : ℝ) (hk : 0≤k)
    (low : ∀ n : ℤ, |(n:ℝ)|<k → coeff f n=0) :
    k^2*(∫ x in (0:ℝ)..period, f x^2) ≤ ∫ x in (0:ℝ)..period,(deriv f x)^2 := by
  have comp (n : ℤ) : k^2*‖coeff f n‖^2 ≤ ‖coeff (deriv f) n‖^2 := by
    by_cases hn : |(n:ℝ)|<k
    · simp [low n hn]
    rw [coeff_deriv h per,norm_mul,norm_mul,Complex.norm_I,one_mul]
    have K := not_lt.mp hn
    have mn : ‖(n:ℂ)‖=|(n:ℝ)| := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    rw [mn,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk K 2) (sq_nonneg _)
  have p := hasSum_le comp ((parseval (hL2_of_ac h)).mul_left (k^2)) (parseval h')
  have hp := inv_pos.mpr period_pos
  exact (le_of_mul_le_mul_left (by convert p using 1;ring) hp)

theorem antiperiodic_mean {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period)
    (ha : Function.Antiperiodic f π) : (∫ x in (0:ℝ)..period,f x)=0 := by
  have B : uIcc (0:ℝ) π⊆uIcc 0 period := by
    rw [uIcc_of_le pi_pos.le,uIcc_of_le period_pos.le]
    exact Icc_subset_Icc le_rfl (by dsimp [period];linarith [pi_pos])
  have C : uIcc π period⊆uIcc 0 period := by
    rw [uIcc_of_le (by dsimp [period];linarith [pi_pos]),uIcc_of_le period_pos.le]
    exact Icc_subset_Icc pi_pos.le le_rfl
  have eq := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=π) f π
  have he : (fun x ↦ f (x+π))=(fun x ↦ -f x) := funext ha
  rw [he,intervalIntegral.integral_neg,zero_add,←two_mul] at eq
  rw [←intervalIntegral.integral_add_adjacent_intervals (h.mono B).continuousOn.intervalIntegrable
    (h.mono C).continuousOn.intervalIntegrable]
  change _ + (∫ x in π..2*π,f x)=0
  linarith

/-- Sharp Wirtinger on every π-antiperiodic absolutely continuous normal
profile with square-integrable derivative. -/
theorem antiperiodic_wirtinger {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (ha : Function.Antiperiodic f π) :
    (∫ x in (0:ℝ)..period, f x^2) ≤ ∫ x in (0:ℝ)..period,(deriv f x)^2 := by
  have per : f period=f 0 := by simpa [period] using ha.periodic_two_mul 0
  have Z : coeff f 0=0 := by
    rw [coeff_pair h.continuousOn.intervalIntegrable]
    simp [cosine,sine,antiperiodic_mean h ha]
  have low (n : ℤ) (hn : |(n:ℝ)|<1) : coeff f n=0 := by
    have hz : n=0 := by
      have hh := abs_lt.mp hn
      have a : -1<n := by exact_mod_cast hh.1
      have b : n<1 := by exact_mod_cast hh.2
      omega
    simpa [hz] using Z
  simpa using spectral_gap h h' per 1 (by norm_num) low

/-- On the orthogonal complement of the constant and both first harmonics,
the H¹ norm is controlled by the exact round Jacobi excess with factor 5/3. -/
theorem high_mode_coercivity {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (per : f period=f 0)
    (low : ∀ n : ℤ, |(n:ℝ)|<2 → coeff f n=0) :
    (∫ x in (0:ℝ)..period,(deriv f x)^2)+(∫ x in (0:ℝ)..period,f x^2) ≤
      (5/3:ℝ)*((∫ x in (0:ℝ)..period,(deriv f x)^2)-(∫ x in (0:ℝ)..period,f x^2)) := by
  linarith only [spectral_gap h h' per 2 (by norm_num) low]

#print axioms coeff_deriv
#print axioms antiperiodic_wirtinger
#print axioms high_mode_coercivity
end
end KiwiLean.S0002.Spectral
