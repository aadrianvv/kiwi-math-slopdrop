import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# R400 §4: the degree identity from the circle winding

Given the rational-exponential factorization on the circle and an
actual continuous full logarithm of z*M with known increment, recover
1+deg(X)-deg(P₀). Each inside root contributes a periodic principal
logarithm of 1-root/z; the only nonperiodic part is the displayed power
of z. The factorization itself and the computation of the winding are
kept as explicit inputs.
-/

open Complex Polynomial Set
open scoped Topology ContinuousMap

namespace KiwiLean.R400

/-- Two continuous logarithms of the same angle-parametrized function
differ by a constant. Normalize them at zero and use uniqueness of the
lift through the actual complex exponential covering. -/
theorem angle_log_increment_eq {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (sameExp : ∀ θ, Complex.exp (f θ) = Complex.exp (g θ)) (θ : ℝ) :
    f θ - f 0 = g θ - g 0 := by
  let base : C(ℝ, ℂ) := ⟨fun u => Complex.exp (f u), Complex.continuous_exp.comp hf⟩
  let F : C(ℝ, ℂ) := ⟨f, hf⟩
  let G : C(ℝ, ℂ) := ⟨fun u => g u + (f 0 - g 0), hg.add continuous_const⟩
  have allowed (u : ℝ) : base u ∈ ({0} : Set ℂ)ᶜ := by
    change Complex.exp (f u) ∉ ({0} : Set ℂ)
    exact fun h => Complex.exp_ne_zero _ (Set.mem_singleton_iff.1 h)
  have anchor : Complex.exp (f 0) = base (0 : ℝ) := rfl
  have twist : Complex.exp (f 0 - g 0) = 1 := by
    rw [Complex.exp_sub, sameExp 0, div_self (Complex.exp_ne_zero _)]
  obtain ⟨chosen, _, unique⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts base anchor allowed
  have fChosen : F = chosen := unique F ⟨rfl, rfl⟩
  have gChosen : G = chosen := by
    apply unique G
    constructor
    · change g 0 + (f 0 - g 0) = f 0
      ring
    · funext u
      change Complex.exp (g u + (f 0 - g 0)) = Complex.exp (f u)
      rw [Complex.exp_add, twist, mul_one, ← sameExp]
  have offset : f θ = g θ + (f 0 - g 0) := congrArg
    (fun H : C(ℝ, ℂ) => H θ) (fChosen.trans gChosen.symm)
  rw [offset]
  ring

private noncomputable def degreeTurn : ℝ := 2 * Real.pi

/-- The actual positively oriented circle at radius R. -/
noncomputable def degreeCircle (R θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable def radiusAngleLog (R θ : ℝ) : ℂ :=
  Complex.log (R : ℂ) + (θ : ℂ) * Complex.I

private theorem degreeCircle_norm {R : ℝ} (positive : 0 < R) (θ : ℝ) :
    ‖degreeCircle R θ‖ = R := by
  simp [degreeCircle, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
    abs_of_nonneg positive.le]

private theorem degreeCircle_ne_zero {R : ℝ} (positive : 0 < R) (θ : ℝ) :
    degreeCircle R θ ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne') (Complex.exp_ne_zero _)

private theorem degreeCircle_closed (R : ℝ) : degreeCircle R degreeTurn = degreeCircle R 0 := by
  simp [degreeCircle, degreeTurn, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

private theorem radiusAngleLog_exp {R : ℝ} (positive : 0 < R) (θ : ℝ) :
    Complex.exp (radiusAngleLog R θ) = degreeCircle R θ := by
  rw [radiusAngleLog, Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr positive.ne')]
  rfl

/-- A factor from an inside root has real part strictly positive, so its
principal logarithm is continuous around the whole circle. -/
private theorem insideFactor_slitPlane {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) (θ : ℝ) :
    1 - a / degreeCircle R θ ∈ Complex.slitPlane := by
  have close : ‖a / degreeCircle R θ‖ < 1 := by
    rw [norm_div, degreeCircle_norm positive]
    exact (div_lt_one positive).2 inside
  have reBound := (abs_le.1 (Complex.abs_re_le_norm (a / degreeCircle R θ))).2
  apply Complex.mem_slitPlane_iff.2
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private noncomputable def insideFactorLog (R : ℝ) (a : ℂ) (θ : ℝ) : ℂ :=
  Complex.log (1 - a / degreeCircle R θ)

private theorem insideFactorLog_continuous {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) : Continuous (insideFactorLog R a) := by
  have circleContinuous : Continuous (degreeCircle R) := by unfold degreeCircle; fun_prop
  have factorContinuous : Continuous (fun θ => 1 - a / degreeCircle R θ) :=
    continuous_const.sub (continuous_const.div circleContinuous (degreeCircle_ne_zero positive))
  apply continuous_iff_continuousAt.2
  intro θ
  have outer : ContinuousAt Complex.log ((fun u : ℝ => 1 - a / degreeCircle R u) θ) :=
    (analyticAt_clog (insideFactor_slitPlane positive inside θ)).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => 1 - a / degreeCircle R u) outer factorContinuous.continuousAt

private theorem insideFactorLog_exp {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) (θ : ℝ) :
    Complex.exp (insideFactorLog R a θ) = 1 - a / degreeCircle R θ :=
  Complex.exp_log (Complex.slitPlane_ne_zero (insideFactor_slitPlane positive inside θ))

private theorem insideFactorLog_closed (R : ℝ) (a : ℂ) :
    insideFactorLog R a degreeTurn = insideFactorLog R a 0 := by
  rw [insideFactorLog, insideFactorLog, degreeCircle_closed]

variable {ι κ : Type*}

/-- Evaluating the nodal polynomial at a nonzero point splits off a
power of that point and one normalized factor for each root, counting
repetition of the node values by counting their indices. -/
theorem nodal_eval_eq_power_mul_normalized (indices : Finset ι) (node : ι → ℂ)
    {z : ℂ} (nonzero : z ≠ 0) :
    (Lagrange.nodal indices node).eval z =
      z ^ indices.card * ∏ i ∈ indices, (1 - node i / z) := by
  rw [Lagrange.eval_nodal, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ nonzero]

/-- Each inside-root factor closes in its logarithm. The remaining
linear term counts the numerator roots, minus the denominator roots,
plus one for the prefactor z. -/
theorem degree_balance_of_circle_log_factorization {R : ℝ} (positive : 0 < R)
    (zeros : Finset ι) (zeroNode : ι → ℂ) (poles : Finset κ) (poleNode : κ → ℂ)
    (zerosInside : ∀ i ∈ zeros, ‖zeroNode i‖ < R)
    (polesInside : ∀ i ∈ poles, ‖poleNode i‖ < R)
    {L M : ℂ → ℂ} {circleLog : ℝ → ℂ} (winding : ℤ)
    (continuousL : Continuous fun θ => L (degreeCircle R θ))
    (continuousLog : Continuous circleLog)
    (factorization : ∀ θ : ℝ, M (degreeCircle R θ) =
      Complex.exp (L (degreeCircle R θ)) * (Lagrange.nodal zeros zeroNode).eval (degreeCircle R θ) /
        (Lagrange.nodal poles poleNode).eval (degreeCircle R θ))
    (isLog : ∀ θ : ℝ, Complex.exp (circleLog θ) = degreeCircle R θ * M (degreeCircle R θ))
    (increment : circleLog (2 * Real.pi) - circleLog 0 =
      (winding : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) :
    (1 : ℤ) + (zeros.card : ℤ) - (poles.card : ℤ) = winding := by
  classical
  let count : ℤ := 1 + (zeros.card : ℤ) - (poles.card : ℤ)
  let logZeros (θ : ℝ) := ∑ i ∈ zeros, insideFactorLog R (zeroNode i) θ
  let logPoles (θ : ℝ) := ∑ i ∈ poles, insideFactorLog R (poleNode i) θ
  let productLog (θ : ℝ) :=
    L (degreeCircle R θ) + (count : ℂ) * radiusAngleLog R θ + logZeros θ - logPoles θ
  have contZeros : Continuous logZeros :=
    continuous_finsetSum zeros (fun i hi => insideFactorLog_continuous positive (zerosInside i hi))
  have contPoles : Continuous logPoles :=
    continuous_finsetSum poles (fun i hi => insideFactorLog_continuous positive (polesInside i hi))
  have contAngle : Continuous (radiusAngleLog R) := by unfold radiusAngleLog; fun_prop
  have contProduct : Continuous productLog :=
    ((continuousL.add (continuous_const.mul contAngle)).add contZeros).sub contPoles
  have expPower (θ : ℝ) : Complex.exp ((count : ℂ) * radiusAngleLog R θ) =
      degreeCircle R θ * (degreeCircle R θ) ^ zeros.card / (degreeCircle R θ) ^ poles.card := by
    dsimp only [count]
    push_cast
    rw [sub_mul, add_mul, one_mul, Complex.exp_sub, Complex.exp_add,
      Complex.exp_nat_mul, Complex.exp_nat_mul, radiusAngleLog_exp positive]
  have expRoots (θ : ℝ) : Complex.exp (logZeros θ) =
      ∏ i ∈ zeros, (1 - zeroNode i / degreeCircle R θ) := by
    change Complex.exp (∑ i ∈ zeros, insideFactorLog R (zeroNode i) θ) = _
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i hi => insideFactorLog_exp positive (zerosInside i hi) θ)
  have expPoles (θ : ℝ) : Complex.exp (logPoles θ) =
      ∏ i ∈ poles, (1 - poleNode i / degreeCircle R θ) := by
    change Complex.exp (∑ i ∈ poles, insideFactorLog R (poleNode i) θ) = _
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i hi => insideFactorLog_exp positive (polesInside i hi) θ)
  have productExp (θ : ℝ) : Complex.exp (productLog θ) = degreeCircle R θ * M (degreeCircle R θ) := by
    have zNe := degreeCircle_ne_zero positive θ
    have dz : (∏ i ∈ poles, (1 - poleNode i / degreeCircle R θ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => Complex.slitPlane_ne_zero (insideFactor_slitPlane positive (polesInside i hi) θ)
    unfold productLog
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, expPower, expRoots, expPoles,
      factorization, nodal_eval_eq_power_mul_normalized zeros zeroNode zNe,
      nodal_eval_eq_power_mul_normalized poles poleNode zNe]
    field_simp [zNe, dz]
  have compare := angle_log_increment_eq continuousLog contProduct
    (fun θ => (isLog θ).trans (productExp θ).symm) degreeTurn
  have zerosClose : logZeros degreeTurn = logZeros 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact insideFactorLog_closed R (zeroNode i)
  have polesClose : logPoles degreeTurn = logPoles 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact insideFactorLog_closed R (poleNode i)
  have step : productLog degreeTurn - productLog 0 =
      (count : ℂ) * ((degreeTurn : ℂ) * Complex.I) := by
    unfold productLog
    rw [degreeCircle_closed, zerosClose, polesClose]
    unfold radiusAngleLog
    simp only [Complex.ofReal_zero, zero_mul]
    ring
  have fi : (winding : ℂ) * ((degreeTurn : ℂ) * Complex.I) =
      (count : ℂ) * ((degreeTurn : ℂ) * Complex.I) := increment.symm.trans (compare.trans step)
  have turnNonzero : ((degreeTurn : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (by unfold degreeTurn; positivity : degreeTurn ≠ 0)
  change count = winding
  exact_mod_cast (mul_right_cancel₀ turnNonzero fi).symm

/-- The literal degree budget used by the residue-moment proof for a
winding of -t. The numerator is presented by its monic root
product, and repeated roots are allowed. -/
theorem degree_budget_of_negative_circle_winding {R : ℝ} (positive : 0 < R)
    (roots : Finset ι) (root : ι → ℂ) (marks : Finset κ) (mark : κ → ℂ)
    (rootsInside : ∀ i ∈ roots, ‖root i‖ < R) (marksInside : ∀ i ∈ marks, ‖mark i‖ < R)
    {L M : ℂ → ℂ} {circleLog : ℝ → ℂ} (t : ℕ)
    (continuousL : Continuous fun θ => L (degreeCircle R θ))
    (continuousLog : Continuous circleLog)
    (factorization : ∀ θ : ℝ, M (degreeCircle R θ) =
      Complex.exp (L (degreeCircle R θ)) * (Lagrange.nodal roots root).eval (degreeCircle R θ) /
        (Lagrange.nodal marks mark).eval (degreeCircle R θ))
    (isLog : ∀ θ : ℝ, Complex.exp (circleLog θ) = degreeCircle R θ * M (degreeCircle R θ))
    (increment : circleLog (2 * Real.pi) - circleLog 0 =
      -(t : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) :
    (Lagrange.nodal roots root).natDegree + t + 1 = marks.card := by
  let winding : ℤ := -(t : ℤ)
  have increment' : circleLog (2 * Real.pi) - circleLog 0 =
      (winding : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    simpa only [winding, Int.cast_neg, Int.cast_natCast] using increment
  have balance := degree_balance_of_circle_log_factorization positive roots root marks mark
    rootsInside marksInside winding continuousL continuousLog factorization isLog increment'
  rw [Lagrange.natDegree_nodal]
  dsimp [winding] at balance
  omega

end KiwiLean.R400
