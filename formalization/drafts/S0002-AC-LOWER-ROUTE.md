# S0002: variational lower bound for all rectifiable antipodal curves, no geodesic spray

**Status 2026-12-23: mathematical bridge and implementation plan, not a fully Lean-checked theorem.** Existing finite Jacobi modules do not yet imply this statement. Below all O constants are uniform over orthonormal frames, depend only on finitely many derivatives of the fixed f, and are uniform for sufficiently small |ε|.

1. Work with the centrally symmetric double of any antipodal rectifiable curve. Reparameterize by **round** arclength on [0,2π], so u(t+π)=-u(t) and |u'|=s a.e. A constant curve cannot connect antipodes. The radial exponential diffeomorphism and antipodal doubling preserve the relevant infimum. The unperturbed length is 2πs. A fixed reference great circle has perturbed length 2π+O(ε²) since its first integrated variation is zero: it suffices to control all competitors with perturbed length at most this upper bound. Uniform tangent norm equivalence gives s=1+O(|ε|).

2. Central antisymmetry kills the zero Fourier coefficient coordinatewise. For the orthogonal projection P₁u=A cos t+B sin t onto frequencies ±1, Parseval and integration by parts for H¹ functions give
   ||u-P₁u||²_H¹ ≤ (5/3)∫(|u'|²-|u|²)= (5/3)·2π(s²−1).
   No finer odd frequency gap is needed: (1+k²)/(k²−1)≤5/3 for |k|≥2. The RHS is nonnegative, so s≥1. The 1D H¹ bound in sup norm and evaluations at 0,π/2,π/4 imply ||A|−1|+||B|−1|+|A·B|=O(√(s−1)). Gram–Schmidt gives an orthonormal (e₁,e₂,n) with e=e₁ cos t+e₂ sin t and ||u−e||_H¹=O(√(s−1)). This also fixes a rotating frame for the later expansion.

3. Exact norm speed for z=u'/|u'| and d=Df(u)[z] is
   s exp(ε(f(u)−f((z+εdu)/sqrt(1+ε²d²)))) sqrt(1+ε²d²).
   All coefficients of its Taylor series through order two are smooth on the compact round unit tangent bundle, with uniform cubic remainder. Its integrated first coefficient is J(u)=∫s(f(u)−f(z)); J(e)=0 and |J(u)-J(e)|=O(||u−e||_H¹) since 1/2≤s≤2. Thus admissibility yields s−1 ≤ C(ε²+|ε|√(s−1)), hence s−1=O(ε²) and ||w||_H¹=O(|ε|), w=u−e. No speed-direction closeness in sup norm is used.

4. In w=a e+b e'+c n the sphere constraint gives a=−|w|²/2 **exactly**, so ||a||_H¹=O(ε²) by the one-dimensional algebra property. The equality
   π(s²−1) = ½∫(|w'|²−|w|²)
   follows by periodic integration by parts for e''=−e and |u|²=|e|²=1. As 2π(s−1)=π(s²−1)−π(s−1)², this and the co-moving coordinates give
   2π(s−1)=½∫(b'²+c'²−c²)+O(|ε|³).
   Here w'=(a'−b)e+(a+b')e'+c'n; terms involving a each have size O(ε³) after integration. The coefficient b is π-periodic and c is π-antiperiodic.

5. Taylor-expand J(u) at (e,e') in the ambient (u,u') variables, smoothly extending f radially in both directions. The first variation is ∫b'(F−RF)+b(F'−(RF)')+cA−c'RA plus O(||a||_H¹). The tangential term is the integral of a derivative and vanishes. Thus J(u)=∫(A+(RA)')c+O(ε²). The velocity remainder is uniformly O(|w'|²+|w|²) **even if a velocity points backwards**: use bounded Hessians when |w'|≤1/2, and bounded Lipschitz/smooth data on the two endpoint annuli when |w'|>1/2, absorbing the linear term in its square. This is the step that would fail if one merely asserted C¹ or pointwise tangential closeness. The second radial Taylor coefficient changes by O(||w||_H¹)=O(|ε|) upon replacing (u,u') by (e,e'); its value at (e,e') is literally Q(F) in the manuscript.

6. Collecting gives ℓε(u) ≥ 2π+ε² Q(F)+½∫(c'²−c²)+ε∫gc−C|ε|³. For the degree-23 trigonometric forcing g the normal minimizing profile η* is the **finite** previously computed Fourier polynomial, with −η*''−η*=−g and no first harmonic. Real integration by parts on the period yields the exact identity
   ½∫(c'²−c²)+ε∫gc = ε² Normal(η*)+½∫((c−εη*)'²−(c−εη*)²).
   The last term is nonnegative by the mean-zero periodic Wirtinger inequality for *all* H¹ profiles, since c and η* are antiperiodic. Thus (uniformly) ℓε(u)≥2π+ε²Q*(n)−C|ε|³. No Geodesic, minimizer existence, positivity of longitude, or pointwise velocity bound on the normal remainder is used. Combining the independent continuous grid margin Q*≥π/16 (still to be formally bridged to this polynomial and all normals) gives the stated ≥2π+πε²/32. The previously explicit finite normal-graph test curves give the matching asymptotic upper estimate.

Formal work in this lane: AC/periodic Parseval–Wirtinger and arbitrary normal Jacobi profiles first; genuine H¹ projection, frame normalization, exact pullback length, uniformly controlled coefficient expansion, rectifiable parameterization and the independent certificate are distinct obligations. No completeness or extremal bound is claimed from the note alone.

## AntiperiodicGap.lean (unchecked source)

````lean
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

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

private def cosine (f : ℝ→ℝ) (n : ℤ) :=
  ∫ x in (0:ℝ)..period, Real.cos ((n:ℝ)*x)*f x
private def sine (f : ℝ→ℝ) (n : ℤ) :=
  ∫ x in (0:ℝ)..period, Real.sin ((n:ℝ)*x)*f x

private lemma ofReal_int {f : ℝ→ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x:ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp h.1,Complex.ofRealCLM.integrable_comp h.2⟩

private lemma coeff_pair {f : ℝ→ℝ} (hi : IntervalIntegrable f volume 0 period) (n : ℤ) :
    coeff f n=(1/period:ℝ) • ((cosine f n:ℂ)-(sine f n:ℂ)*Complex.I) := by
  have K (x : ℝ) :
      fourier (-n) (x:AddCircle (period-0))=
        Real.cos ((n:ℝ)*x)-(Real.sin ((n:ℝ)*x):ℂ)*Complex.I := by
    rw [fourier_coe_apply]
    have p : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have e : (2*(π:ℂ)*Complex.I*(-(n:ℂ))*x)/(period-0:ℝ)=
        ((-((n:ℝ)*x):ℝ):ℂ)*Complex.I := by
      push_cast
      dsimp [period]
      push_cast
      field_simp [p]
      <;> ring
    push_cast
    rw [e,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    push_cast; ring
  have c := ofReal_int (hi.continuousOn_mul (g:=fun x : ℝ ↦ Real.cos ((n:ℝ)*x)) (by fun_prop))
  have s := ofReal_int (hi.continuousOn_mul (g:=fun x : ℝ ↦ Real.sin ((n:ℝ)*x)) (by fun_prop))
  rw [coeff,fourierCoeffOn_eq_integral,sub_zero]
  congr 1
  calc
    _ = ∫ x in (0:ℝ)..period, ((Real.cos ((n:ℝ)*x)*f x:ℝ):ℂ) -
        ((Real.sin ((n:ℝ)*x)*f x:ℝ):ℂ)*Complex.I := by
      apply intervalIntegral.integral_congr
      intro x _
      rw [show (fourier (-n) (x:AddCircle period))=
        Real.cos ((n:ℝ)*x)-(Real.sin ((n:ℝ)*x):ℂ)*Complex.I by simpa only [sub_zero] using K x]
      simp only [smul_eq_mul,Complex.ofReal_mul]; ring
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

private lemma hL2_of_ac {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period) : MemLp f 2 dμ := by
  obtain ⟨C,hC⟩ := h.exists_bound
  apply MemLp.of_bound h.continuousOn.intervalIntegrable.1.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 period) measurableSet_Ioc] with x hx
  exact hC x (by rw [uIcc_of_le period_pos.le];exact ⟨hx.1.le,hx.2⟩)

private lemma parseval {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    HasSum (fun n : ℤ ↦ ‖coeff f n‖^2) (period⁻¹*(∫ x in (0:ℝ)..period,f x^2)) := by
  have hc : MemLp (fun x ↦ (f x:ℂ)) 2 dμ := Complex.ofRealCLM.lipschitz.comp_memLp (by simp) h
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
  exact (le_of_mul_le_mul_left (by convert p using 1 <;> ring) hp)

private lemma antiperiodic_mean {f : ℝ→ℝ} (h : AbsolutelyContinuousOnInterval f 0 period)
    (ha : Function.Antiperiodic f π) : (∫ x in (0:ℝ)..period,f x)=0 := by
  have B : uIcc (0:ℝ) π⊆uIcc 0 period := by
    rw [uIcc_of_le pi_pos.le,uIcc_of_le period_pos.le]
    exact Icc_subset_Icc le_rfl (by dsimp [period];linarith [pi_pos])
  have C : uIcc π period⊆uIcc 0 period := by
    rw [uIcc_of_le (by dsimp [period];linarith [pi_pos]),uIcc_of_le period_pos.le]
    exact Icc_subset_Icc pi_pos.le le_rfl
  have eq := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=π) f π
  simp only [ha,zero_add,←two_mul,intervalIntegral.integral_neg] at eq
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

````
