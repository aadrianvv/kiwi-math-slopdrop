module

public import KiwiLean.R400.FourierIntervalReplay
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400 §5: the Jacobi product logarithmic-derivative estimate

For either source product, each factor contributes at most
π m R^m/(1-R^m) at nome modulus R. Each of the two exponent
families is injective. Adding the common product, the squared product,
and the quarter-power prefactor gives the coefficients 3 and 1/4
in PROOF.md:172–176.

The estimates here are theorems about the actual infinite products.
Their identification with theta series is a separate input.
-/

namespace KiwiLean.R400.JacobiProduct

open Set Filter IntervalReplay
open scoped Topology
noncomputable section

/-- Upper half-plane of the theta argument, as an open subset of ℂ. -/
def upper : Set ℂ := {z | 0 < z.im}

theorem isOpen_upper : IsOpen upper := by
  exact isOpen_lt continuous_const Complex.continuous_im

/-- The absolute nome used in the strip estimate. -/
def radius (z : ℂ) : ℝ := Real.exp (-Real.pi * z.im)

theorem norm_nome (z : ℂ) : ‖exactNome z‖ = radius z := by
  rw [exactNome, Complex.norm_exp, radius]
  simp [Complex.mul_re, Complex.mul_im]

theorem radius_pos (z : ℂ) : 0 < radius z := Real.exp_pos _

theorem radius_lt_one {z : ℂ} (hz : z ∈ upper) : radius z < 1 := by
  unfold radius
  rw [Real.exp_lt_one_iff]
  change 0 < z.im at hz
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos hz]

/-- One Euler factor 1 + ε q^m; the applications take ε = ±1. -/
def factor (ε : ℂ) (m : ℕ) (z : ℂ) : ℂ := 1 + ε * exactNome z ^ m

/-- Euler product along a positive exponent family. -/
def factorProduct (ε : ℂ) (m : ℕ → ℕ) (z : ℂ) : ℂ := ∏' n : ℕ, factor ε (m n) z

private theorem product_locally_uniform (ε : ℂ) (m : ℕ → ℕ)
    (unit : ‖ε‖ = 1) (distinct : Function.Injective m) :
    MultipliableLocallyUniformlyOn (fun n z => factor ε (m n) z) upper := by
  have disc : MultipliableLocallyUniformlyOn
      (fun n (q : ℂ) => 1 + ε * q ^ (m n)) (Metric.ball 0 1) := by
    use fun q => ∏' n : ℕ, (1 + ε * q ^ (m n))
    apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
    intro K hK hcK
    rcases K.eq_empty_or_nonempty with empty | inhabited
    · rw [empty, hasProdUniformlyOn_iff_tendstoUniformlyOn]
      exact tendstoUniformlyOn_empty
    obtain ⟨q₀, q₀mem, _, largest⟩ := hcK.exists_sSup_image_eq_and_ge inhabited
      (show ContinuousOn (fun q : ℂ => ‖q‖) K by fun_prop)
    have interior : ‖q₀‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hK q₀mem
    have majorant : Summable (fun n : ℕ => ‖q₀‖ ^ (m n)) :=
      (summable_geometric_of_lt_one (norm_nonneg q₀) interior).comp_injective distinct
    exact majorant.hasProdUniformlyOn_nat_one_add hcK
      (.of_forall fun n q qmem => by
        rw [norm_mul, unit, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg q) (largest q qmem) _)
      (fun _ => by fun_prop)
  exact disc.comp exactNome
    (fun z hz => by simpa [Metric.mem_ball, dist_zero_right, norm_nome] using radius_lt_one hz)
    (by unfold exactNome; fun_prop)

private theorem factor_norm_lower (ε : ℂ) (m : ℕ) (z : ℂ) (unit : ‖ε‖ = 1) :
    1 - radius z ^ m ≤ ‖factor ε m z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (- (ε * exactNome z ^ m))
  simpa [factor, norm_mul, unit, norm_pow, norm_nome] using h

theorem factor_ne_zero (ε : ℂ) (m : ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (positive : 0 < m) (hz : z ∈ upper) : factor ε m z ≠ 0 := by
  have hr := pow_lt_one₀ (radius_pos z).le (radius_lt_one hz) (Nat.ne_of_gt positive)
  exact norm_pos_iff.mp ((sub_pos.mpr hr).trans_le (factor_norm_lower ε m z unit))

theorem factorProduct_ne_zero (ε : ℂ) (m : ℕ → ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (distinct : Function.Injective m) (positive : ∀ n, 0 < m n)
    (hz : z ∈ upper) : factorProduct ε m z ≠ 0 := by
  exact tprod_one_add_ne_zero_of_summable (f := fun n => ε * exactNome z ^ m n)
    (fun n => factor_ne_zero ε (m n) unit (positive n) hz)
    (by
      simpa [norm_mul, unit, norm_pow, norm_nome, Function.comp_def] using
        (summable_geometric_of_lt_one (radius_pos z).le (radius_lt_one hz)).comp_injective distinct)

theorem factorProduct_differentiableAt (ε : ℂ) (m : ℕ → ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (distinct : Function.Injective m) (hz : z ∈ upper) :
    DifferentiableAt ℂ (factorProduct ε m) z := by
  have h := (product_locally_uniform ε m unit distinct).hasProdLocallyUniformlyOn
  apply (h.differentiableOn ?_ isOpen_upper).differentiableAt (isOpen_upper.mem_nhds hz)
  exact .of_forall (fun s => by
    simpa [Finset.prod_fn, factor, exactNome] using
      (DifferentiableOn.finsetProd (s := upper) (u := s)
        (fun (i : ℕ) _ => show DifferentiableOn ℂ
          (fun z : ℂ => 1 + ε * Complex.exp (Complex.I * (Real.pi : ℂ) * z) ^ m i) upper by
            fun_prop)))

theorem nome_pow_eq_exp (z : ℂ) (m : ℕ) :
    exactNome z ^ m = Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) * z) := by
  rw [exactNome, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem logDeriv_factor (ε : ℂ) (m : ℕ) (z : ℂ) :
    logDeriv (factor ε m) z =
      ((Complex.I * (Real.pi : ℂ)) * (m : ℂ) * (ε * exactNome z ^ m)) /
        factor ε m z := by
  have hd : HasDerivAt (factor ε m)
      ((Complex.I * (Real.pi : ℂ)) * (m : ℂ) * (ε * exactNome z ^ m)) z := by
    have ha := (Complex.hasDerivAt_exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) * z)).comp z
      ((hasDerivAt_id z).const_mul (Complex.I * (Real.pi : ℂ) * (m : ℂ)))
    convert (ha.const_mul ε).const_add 1 using 1
    · funext x
      exact congrArg (fun w : ℂ => 1 + ε * w) (nome_pow_eq_exp x m)
    · rw [nome_pow_eq_exp]
      ring
  simp only [logDeriv, Pi.div_apply, hd.deriv]

/-- The Lambert-type sum in line 175. The zero term is zero (division is
total), so this is the usual sum over m ≥ 1. -/
def lambertMajorant (R : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) * R ^ m / (1 - R ^ m)

private theorem lambertTerm_le (R : ℝ) (hn : 0 ≤ R) (hR : R < 1) (m : ℕ) :
    (m : ℝ) * R ^ m / (1 - R ^ m) ≤ (m : ℝ) * R ^ m / (1 - R) := by
  by_cases hz : m = 0
  · simp [hz]
  · have hp : R ^ m ≤ R := pow_le_of_le_one hn hR.le hz
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hR) (sub_le_sub_left hp 1)

private theorem summable_lambert (R : ℝ) (hn : 0 ≤ R) (hR : R < 1) :
    Summable (fun m : ℕ => (m : ℝ) * R ^ m / (1 - R ^ m)) := by
  have rs : ‖R‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hR
  have majorant := (hasSum_coe_mul_geometric_of_norm_lt_one rs).summable.mul_right (1 - R)⁻¹
  exact (by simpa only [← div_eq_mul_inv] using majorant :
      Summable (fun m : ℕ => (m : ℝ) * R ^ m / (1 - R))).of_nonneg_of_le
    (fun m => div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hn hR.le)))
    (lambertTerm_le R hn hR)

theorem lambertMajorant_le (R : ℝ) (hn : 0 ≤ R) (hR : R < 1) :
    lambertMajorant R ≤ R / (1 - R) ^ 3 := by
  have rs : ‖R‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hR
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one rs).mul_right (1 - R)⁻¹
  have hc : (1 - R : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hR)
  have hexact : HasSum (fun m : ℕ => (m : ℝ) * R ^ m / (1 - R)) (R / (1 - R) ^ 3) := by
    convert hsum using 1
    · funext n
      rw [div_eq_mul_inv]
    · field_simp
  exact (Summable.tsum_le_tsum (lambertTerm_le R hn hR)
    (summable_lambert R hn hR) hexact.summable).trans_eq hexact.tsum_eq

theorem logDeriv_factor_norm_le (ε : ℂ) (m : ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (positive : 0 < m) (hz : z ∈ upper) :
    ‖logDeriv (factor ε m) z‖ ≤ Real.pi * ((m : ℝ) * radius z ^ m / (1 - radius z ^ m)) := by
  have hp := pow_lt_one₀ (radius_pos z).le (radius_lt_one hz) (Nat.ne_of_gt positive)
  rw [logDeriv_factor, norm_div]
  have numerator :
      ‖Complex.I * (Real.pi : ℂ) * (m : ℂ) * (ε * exactNome z ^ m)‖ =
        Real.pi * ((m : ℝ) * radius z ^ m) := by
    simp [norm_pow, norm_nome, unit, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, mul_assoc]
  rw [numerator, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left
    (mul_nonneg Real.pi_pos.le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (radius_pos z).le _)))
    (sub_pos.mpr hp) (factor_norm_lower ε m z unit)

/-- The factor family is differentiated at the level of its actual
locally uniformly convergent product, not just as a formal power series. -/
theorem logDeriv_factorProduct_eq_tsum (ε : ℂ) (m : ℕ → ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (distinct : Function.Injective m) (positive : ∀ n, 0 < m n)
    (hz : z ∈ upper) :
    logDeriv (factorProduct ε m) z = ∑' n : ℕ, logDeriv (factor ε (m n)) z := by
  have lambert := (summable_lambert (radius z) (radius_pos z).le (radius_lt_one hz)).mul_left Real.pi
  have norms : Summable (fun n : ℕ => ‖logDeriv (factor ε (m n)) z‖) :=
    (lambert.comp_injective distinct).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => logDeriv_factor_norm_le ε (m n) unit (positive n) hz)
  exact logDeriv_tprod_eq_tsum isOpen_upper hz
    (fun n => factor_ne_zero ε (m n) unit (positive n) hz)
    (fun n => by unfold factor exactNome; fun_prop)
    norms.of_norm (product_locally_uniform ε m unit distinct)
    (factorProduct_ne_zero ε m unit distinct positive hz)

theorem logDeriv_factorProduct_bound (ε : ℂ) (m : ℕ → ℕ) {z : ℂ}
    (unit : ‖ε‖ = 1) (distinct : Function.Injective m) (positive : ∀ n, 0 < m n)
    (hz : z ∈ upper) :
    ‖logDeriv (factorProduct ε m) z‖ ≤ Real.pi * lambertMajorant (radius z) := by
  have lambert := (summable_lambert (radius z) (radius_pos z).le (radius_lt_one hz)).mul_left Real.pi
  have norms : Summable (fun n : ℕ => ‖logDeriv (factor ε (m n)) z‖) :=
    (lambert.comp_injective distinct).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => logDeriv_factor_norm_le ε (m n) unit (positive n) hz)
  rw [logDeriv_factorProduct_eq_tsum ε m unit distinct positive hz]
  refine (norm_tsum_le_tsum_norm norms).trans ?_
  unfold lambertMajorant
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum_of_inj m distinct
    (fun i _ => mul_nonneg Real.pi_pos.le
      (div_nonneg (mul_nonneg (Nat.cast_nonneg i) (pow_nonneg (radius_pos z).le i))
        (sub_nonneg.mpr (pow_le_one₀ (radius_pos z).le (radius_lt_one hz).le))))
    (fun n => logDeriv_factor_norm_le ε (m n) unit (positive n) hz) norms lambert

/-- Common even factors 1 - q^(2n), with n starting at 1. -/
def evenExponent (n : ℕ) : ℕ := 2 * (n + 1)

/-- In the first case the repeated factors are odd; in the second they
are even. Both have positive, distinct exponents. -/
def plusExponent (t n : ℕ) : ℕ := if t = 1 then 2 * n + 1 else evenExponent n

private theorem even_injective : Function.Injective evenExponent := by
  intro a b hab
  unfold evenExponent at hab
  omega

private theorem even_positive (n : ℕ) : 0 < evenExponent n := by
  unfold evenExponent
  omega

private theorem plus_injective (t : ℕ) : Function.Injective (plusExponent t) := by
  by_cases h : t = 1
  · intro a b hab
    simp [plusExponent, h] at hab
    omega
  · have eq : plusExponent t = evenExponent := funext fun n => by simp [plusExponent, h]
    rw [eq]
    exact even_injective

private theorem plus_positive (t n : ℕ) : 0 < plusExponent t n := by
  by_cases h : t = 1
  · simp [plusExponent, h]
  · simpa [plusExponent, h] using even_positive n

/-- The branch-free prefactor 2 exp(iπτ/4) in the theta2 product. -/
def quarterPrefactor (z : ℂ) : ℂ := 2 * Complex.exp ((Complex.I * (Real.pi : ℂ) / 4) * z)

def thetaPrefactor (t : ℕ) (z : ℂ) : ℂ := if t = 1 then 1 else quarterPrefactor z

/-- Exact right-hand sides of the two classical Jacobi product
identities: for t = 1, theta3; otherwise, theta2. -/
def thetaProduct (t : ℕ) (z : ℂ) : ℂ :=
  thetaPrefactor t z * (factorProduct (-1) evenExponent z * factorProduct 1 (plusExponent t) z ^ 2)

theorem thetaPrefactor_ne_zero (t : ℕ) (z : ℂ) : thetaPrefactor t z ≠ 0 := by
  unfold thetaPrefactor
  split
  · exact one_ne_zero
  · exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

theorem thetaPrefactor_differentiable (t : ℕ) : Differentiable ℂ (thetaPrefactor t) := by
  by_cases h : t = 1
  · have eq : thetaPrefactor t = fun _ => (1 : ℂ) := funext fun _ => ite_eq_left h
    rw [eq]
    exact differentiable_const _
  · have eq : thetaPrefactor t = quarterPrefactor := funext fun _ => ite_eq_right h
    rw [eq]
    unfold quarterPrefactor
    fun_prop

theorem logDeriv_quarterPrefactor (z : ℂ) :
    logDeriv quarterPrefactor z = Complex.I * (Real.pi : ℂ) / 4 := by
  let a : ℂ := Complex.I * (Real.pi : ℂ) / 4
  have he := (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  have hd : HasDerivAt quarterPrefactor (2 * (Complex.exp (a * z) * a)) z := by
    convert he.const_mul (2 : ℂ) using 1
    · rfl
    · simp only [mul_one]
  change deriv quarterPrefactor z / quarterPrefactor z = a
  rw [hd.deriv]
  change 2 * (Complex.exp (a * z) * a) / (2 * Complex.exp (a * z)) = a
  field_simp [Complex.exp_ne_zero]

theorem logDeriv_prefactor_bound (t : ℕ) (z : ℂ) :
    ‖logDeriv (thetaPrefactor t) z‖ ≤ Real.pi / 4 := by
  by_cases h : t = 1
  · have eq : thetaPrefactor t = fun _ => (1 : ℂ) := funext fun _ => ite_eq_left h
    rw [eq]
    simpa [logDeriv, Pi.div_apply] using (show 0 ≤ Real.pi / 4 by positivity)
  · have eq : thetaPrefactor t = quarterPrefactor := funext fun _ => ite_eq_right h
    rw [eq, logDeriv_quarterPrefactor, norm_div]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]

theorem thetaProduct_ne_zero (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    thetaProduct t z ≠ 0 :=
  mul_ne_zero (thetaPrefactor_ne_zero t z) (mul_ne_zero
    (factorProduct_ne_zero (-1) evenExponent (by simp) even_injective even_positive hz)
    (pow_ne_zero 2 (factorProduct_ne_zero 1 (plusExponent t) (by simp) (plus_injective t)
      (plus_positive t) hz)))

theorem thetaProduct_differentiableAt (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    DifferentiableAt ℂ (thetaProduct t) z :=
  (thetaPrefactor_differentiable t z).fun_mul
    ((factorProduct_differentiableAt (-1) evenExponent (by simp) even_injective hz).fun_mul
      ((factorProduct_differentiableAt 1 (plusExponent t) (by simp) (plus_injective t) hz).fun_pow 2))

theorem logDeriv_thetaProduct (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    logDeriv (thetaProduct t) z =
      logDeriv (thetaPrefactor t) z + (logDeriv (factorProduct (-1) evenExponent) z +
        2 * logDeriv (factorProduct 1 (plusExponent t)) z) := by
  have evenVal := factorProduct_ne_zero (-1) evenExponent (by simp) even_injective even_positive hz
  have plusVal := factorProduct_ne_zero 1 (plusExponent t) (by simp) (plus_injective t)
    (plus_positive t) hz
  have evenDiff := factorProduct_differentiableAt (-1) evenExponent (by simp) even_injective hz
  have plusDiff := factorProduct_differentiableAt 1 (plusExponent t) (by simp) (plus_injective t) hz
  unfold thetaProduct
  rw [logDeriv_fun_mul (f := thetaPrefactor t)
    (g := fun x => factorProduct (-1) evenExponent x * factorProduct 1 (plusExponent t) x ^ 2)
    z (thetaPrefactor_ne_zero t z) (mul_ne_zero evenVal (pow_ne_zero 2 plusVal))
    (thetaPrefactor_differentiable t z) (evenDiff.fun_mul (plusDiff.fun_pow 2))]
  rw [logDeriv_fun_mul (f := factorProduct (-1) evenExponent)
    (g := fun x => factorProduct 1 (plusExponent t) x ^ 2)
    z evenVal (pow_ne_zero 2 plusVal) evenDiff (plusDiff.fun_pow 2),
    logDeriv_fun_pow plusDiff 2]
  norm_num

/-- First inequality in line 175, for either Jacobi product. -/
theorem thetaProduct_logDeriv_le_lambert (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    ‖logDeriv (thetaProduct t) z‖ ≤
      Real.pi * (1 / 4 + 3 * lambertMajorant (radius z)) := by
  have he := logDeriv_factorProduct_bound (-1) evenExponent (by simp) even_injective even_positive hz
  have hp := logDeriv_factorProduct_bound 1 (plusExponent t) (by simp) (plus_injective t)
    (plus_positive t) hz
  rw [logDeriv_thetaProduct t hz]
  calc
    _ ≤ ‖logDeriv (thetaPrefactor t) z‖ + (‖logDeriv (factorProduct (-1) evenExponent) z‖ +
        2 * ‖logDeriv (factorProduct 1 (plusExponent t)) z‖) := by
        grw [norm_add_le, norm_add_le, norm_mul]
        norm_num
    _ ≤ _ := by linarith [logDeriv_prefactor_bound t z]

/-- Closed form in line 176, for either Jacobi product. -/
theorem thetaProduct_logDeriv_bound (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    ‖logDeriv (thetaProduct t) z‖ ≤
      Real.pi * (1 / 4 + 3 * radius z / (1 - radius z) ^ 3) := by
  have h := lambertMajorant_le (radius z) (radius_pos z).le (radius_lt_one hz)
  refine (thetaProduct_logDeriv_le_lambert t hz).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [mul_div_assoc]
  linarith

/-- Convert the product estimate to an independently defined theta
function once its actual Jacobi identity is known on the upper half-plane. -/
theorem theta_logDeriv_bound_of_identification (t : ℕ) (theta : ℂ → ℂ)
    (jacobi : Set.EqOn theta (thetaProduct t) upper) {z : ℂ} (hz : z ∈ upper) :
    ‖logDeriv theta z‖ ≤ Real.pi * (1 / 4 + 3 * radius z / (1 - radius z) ^ 3) := by
  have nearby : theta =ᶠ[𝓝 z] thetaProduct t := by
    filter_upwards [isOpen_upper.mem_nhds hz] with x hx
    exact jacobi hx
  simp only [logDeriv, Pi.div_apply, nearby.deriv_eq, jacobi hz]
  exact thetaProduct_logDeriv_bound t hz

end
end KiwiLean.R400.JacobiProduct
