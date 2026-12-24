import KiwiLean.S0005.Angular

/-! # The angular observation compressed to a single real coordinate

On the unit circle the real part determines a point up to conjugation.
Thus the sum of the two opposite Fourier modes is observable. -/
noncomputable section
namespace KiwiLean.S0005.Fold
open MeasureTheory Set Topology Filter BoundedContinuousFunction
set_option autoImplicit false

abbrev Segment := ↥(Icc (-1:ℝ) 1)
abbrev ScalarLaw := ProbabilityMeasure Segment

def projection (u : Circle) : Segment :=
  ⟨(u:ℂ).re,abs_le.mp ((Complex.abs_re_le_norm (u:ℂ)).trans_eq (Circle.norm_coe u))⟩

theorem projection_cont : Continuous projection :=
  (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _

def lift (x : Segment) : ℂ := ⟨x,Real.sqrt (1-(x:ℝ)^2)⟩

theorem lift_ne (x : Segment) : lift x ≠ 0 := by
  intro h
  have e : (x:ℝ) = 0 := congrArg Complex.re h
  have f := congrArg Complex.im h
  simp [lift,e] at f

theorem lift_cont : Continuous lift := by
  have e : lift = fun x : Segment => ((x:ℝ):ℂ) +
      (Real.sqrt (1-(x:ℝ)^2) : ℂ)*Complex.I := by
    funext x
    exact (Complex.re_add_im (lift x)).symm
  rw [e]
  fun_prop

theorem lift_projection (u : Circle) :
    lift (projection u) = (u:ℂ) ∨ lift (projection u) = star (u:ℂ) := by
  have e : Real.sqrt (1-(u:ℂ).re^2) = |(u:ℂ).im| := by
    have d := Complex.sq_norm_sub_sq_re (u:ℂ)
    rw [Circle.norm_coe,one_pow] at d
    rw [d,Real.sqrt_sq_eq_abs]
  rcases le_total 0 (u:ℂ).im with h|h
  · left
    exact Complex.ext rfl (e.trans (abs_of_nonneg h))
  right
  exact Complex.ext rfl (e.trans (abs_of_nonpos h))

def test (k : ℤ) : Segment →ᵇ ℂ :=
  mkOfCompact ⟨fun x => lift x ^ k + lift x ^ (-k),
    (lift_cont.zpow₀ k (fun x => Or.inl (lift_ne x))).add
      (lift_cont.zpow₀ (-k) (fun x => Or.inl (lift_ne x)))⟩

theorem test_projection (k : ℤ) (u : Circle) :
    test k (projection u) = (u:ℂ)^k + (u:ℂ)^(-k) := by
  change lift _ ^ k + lift _ ^ (-k) = _
  rcases lift_projection u with h|h
  · rw [h]
  rw [h,show star (u:ℂ) = (u:ℂ)⁻¹ from (Circle.coe_inv_eq_conj u).symm,
    inv_zpow,inv_zpow,zpow_neg,inv_inv,add_comm]

def scalar (w : ℝ → ℂ) : ScalarLaw := unitTime.map (projection ∘ phase ∘ w)

def coefficient (k : ℤ) (ν : ScalarLaw) := ∫ x, test k x ∂(ν : Measure Segment)

theorem coefficient_cont (k : ℤ) : Continuous (coefficient k) := by
  rw [continuous_iff_continuousAt]
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 ν)) (test k)

#print axioms test_projection
end KiwiLean.S0005.Fold
