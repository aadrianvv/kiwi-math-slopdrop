module

public import KiwiLean.R400.JacobiNormalization
public import KiwiLean.R400.ThetaUniqueness
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# The Jacobi triple product at the actual complex nome

Two exact entire functions of w (auxiliary argument z = exp w), the
Euler product and the standard two-variable theta series, obey the same
two Jacobi shift laws. Use the proved one-dimensional uniqueness and the
explicit nonzero Euler pentagonal normalization point.
-/

namespace KiwiLean.R400.JacobiIdentification

open JacobiNormalization ThetaUniqueness StripFourier Set
noncomputable section

private theorem mulI_ne_zero : (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero

private theorem twiceMulI_ne_zero : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- Each auxiliary Euler subproduct is entire in the log argument.
The radius of the *nome* is fixed below one; exp w is bounded on
any chosen compact set of the auxiliary variable. -/
theorem plusLog_differentiable (L : ℂ) (hq : ‖Complex.exp L‖ < 1) :
    Differentiable ℂ (fun w => ∏' n : ℕ, plusFactor L (Complex.exp w) n) := by
  have localUniform : MultipliableLocallyUniformlyOn
      (fun (n : ℕ) w => plusFactor L (Complex.exp w) n) Set.univ := by
    use fun w => ∏' n : ℕ, plusFactor L (Complex.exp w) n
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    rcases K.eq_empty_or_nonempty with empty | inhabited
    · rw [empty, hasProdUniformlyOn_iff_tendstoUniformlyOn]
      exact tendstoUniformlyOn_empty
    obtain ⟨w₀, _, _, maximum⟩ := hK.exists_sSup_image_eq_and_ge inhabited
      (show ContinuousOn (fun w : ℂ => ‖Complex.exp w‖) K by fun_prop)
    have inj : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro a b h
      change 2 * a + 1 = 2 * b + 1 at h
      omega
    have realMajorant : Summable (fun n : ℕ => ‖Complex.exp w₀‖ * ‖Complex.exp L‖ ^ (2 * n + 1)) :=
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).comp_injective inj).mul_left _
    exact realMajorant.hasProdUniformlyOn_nat_one_add hK
      (.of_forall fun n w hw => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (maximum w hw) (pow_nonneg (norm_nonneg _) _))
      (fun _ => by fun_prop)
  apply differentiableOn_univ.mp
  apply localUniform.hasProdLocallyUniformlyOn.differentiableOn _ isOpen_univ
  exact .of_forall fun s => by
    simpa [Finset.prod_fn] using (DifferentiableOn.finsetProd (s := Set.univ) (u := s)
      (fun (n : ℕ) _ => show DifferentiableOn ℂ (fun w => plusFactor L (Complex.exp w) n) Set.univ by
        unfold plusFactor
        fun_prop))

theorem productLog_differentiable (L : ℂ) (hq : ‖Complex.exp L‖ < 1) :
    Differentiable ℂ (fun w => JacobiProductAt L (Complex.exp w)) := by
  have plus := plusLog_differentiable L hq
  have minus := plus.comp (differentiable_neg : Differentiable ℂ fun w : ℂ => -w)
  simp only [Function.comp_def, Complex.exp_neg] at minus
  exact (plus.mul minus).const_mul _

private theorem tau_im (L : ℂ) : (L / ((Real.pi : ℂ) * Complex.I)).im = -L.re / Real.pi := by
  have algebra : L / ((Real.pi : ℂ) * Complex.I) = (-Complex.I * L) / (Real.pi : ℂ) := by
    have piNe : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [piNe, Complex.I_ne_zero]
    ring_nf
    simp
  rw [algebra, Complex.div_ofReal_im]
  simp [Complex.mul_im, Complex.neg_im]

/-- Use Mathlib's genuine two-variable series for holomorphy. The
conversion also pins the sign and factor of two in the auxiliary
coordinate. -/
theorem bilateralTheta_eq_mathlib (L w : ℂ) :
    bilateralTheta L (Complex.exp w) =
      jacobiTheta₂ (w / (2 * (Real.pi : ℂ) * Complex.I)) (L / ((Real.pi : ℂ) * Complex.I)) := by
  unfold bilateralTheta jacobiTheta₂
  apply tsum_congr
  intro j
  rw [bilateralTerm, ← Complex.exp_int_mul, ← Complex.exp_add, jacobiTheta₂_term]
  have piNe : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  field_simp [piNe, Complex.I_ne_zero]
  ring

theorem thetaLog_differentiable (L : ℂ) (negative : L.re < 0) :
    Differentiable ℂ (fun w => bilateralTheta L (Complex.exp w)) := by
  have k : 0 < (L / ((Real.pi : ℂ) * Complex.I)).im := by
    rw [tau_im]
    exact div_pos (neg_pos.mpr negative) Real.pi_pos
  have entire : Differentiable ℂ (fun w => jacobiTheta₂ w (L / ((Real.pi : ℂ) * Complex.I))) :=
    fun w => differentiableAt_jacobiTheta₂_fst w k
  simpa only [bilateralTheta_eq_mathlib, Function.comp_def] using
    entire.comp (show Differentiable ℂ (fun w : ℂ => w / (2 * (Real.pi : ℂ) * Complex.I)) by fun_prop)

private theorem exp_logPeriod (w : ℂ) :
    Complex.exp (w + (period : ℂ) * Complex.I) = Complex.exp w := by
  rw [Complex.exp_add]
  have h : (period : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
    unfold period
    push_cast
    rfl
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

theorem jacobiTriple_at_exp (L w : ℂ) (negative : L.re < 0) :
    JacobiProductAt L (Complex.exp w) = bilateralTheta L (Complex.exp w) := by
  let P : ℂ → ℂ := fun v => JacobiProductAt L (Complex.exp v)
  let T : ℂ → ℂ := fun v => bilateralTheta L (Complex.exp v)
  have normQ : ‖Complex.exp L‖ < 1 := by rw [Complex.norm_exp, Real.exp_lt_one_iff]; exact negative
  let η : ℂ := 2 * L / 3
  have sameL : 3 * η / 2 = L := by unfold η; ring
  have hEta : ‖Complex.exp η‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    change (2 * L / 3).re < 0
    simp [Complex.mul_re, Complex.div_ofNat_re]
    linarith
  let w₀ : ℂ := (Real.pi : ℂ) * Complex.I - η / 2
  have normPoint : Complex.exp w₀ = normalizingPoint η := by
    unfold w₀ normalizingPoint
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, neg_div]
  have Pperiodic : EntirePeriodic P := fun v => congrArg (JacobiProductAt L) (exp_logPeriod v)
  have Tperiodic : EntirePeriodic T := fun v => congrArg (bilateralTheta L) (exp_logPeriod v)
  have qShift (v : ℂ) : Complex.exp (v + 2 * L) = Complex.exp L ^ 2 * Complex.exp v := by
    rw [Complex.exp_add]
    have h := Complex.exp_nat_mul L 2
    norm_num at h
    rw [h, mul_comm]
  have weight (v : ℂ) : Complex.exp (-L - v) = (Complex.exp L * Complex.exp v)⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    ring
  have Pshift : ThetaShift L P := by
    intro v
    change JacobiProductAt L (Complex.exp (v + 2 * L)) = _
    rw [qShift, jacobiProduct_shift L (Complex.exp v) normQ (Complex.exp_ne_zero _), weight]
  have Tshift : ThetaShift L T := by
    intro v
    change bilateralTheta L (Complex.exp (v + 2 * L)) = _
    rw [qShift, bilateralTheta_shift L (Complex.exp v) (Complex.exp_ne_zero _), weight]
  have normalized : P w₀ = T w₀ := by
    change JacobiProductAt L (Complex.exp w₀) = bilateralTheta L (Complex.exp w₀)
    rw [normPoint, ← sameL]
    exact normalized_product_matches_series η hEta
  have normValue : T w₀ ≠ 0 := by
    change bilateralTheta L (Complex.exp w₀) ≠ 0
    rw [normPoint, ← sameL]
    exact normalization_value_ne_zero η hEta
  exact congrFun (unique_of_same_normalization L w₀ P T
    (productLog_differentiable L normQ) (thetaLog_differentiable L negative)
    Pperiodic Tperiodic Pshift Tshift normalized normValue) w

end
end KiwiLean.R400.JacobiIdentification
