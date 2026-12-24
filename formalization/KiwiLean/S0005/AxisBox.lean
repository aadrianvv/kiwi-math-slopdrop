import KiwiLean.S0005.FoldDecoder

/-! # A Borel inverse of ordinary bivariate moments on compact supports

The coordinates of interest are squared radius and the scalar projection.
They need not be continuous in time. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set MeasureTheory Fold BoundedContinuousFunction Metric Topology
set_option autoImplicit false

abbrev Box (n : ℕ) := ↥(closedBall (0:ℝ × ℝ) (n:ℝ))
def embed (n : ℕ) (μ : ProbabilityMeasure (Box n)) : AxisLaw := μ.map Subtype.val
def powers (μ : AxisLaw) : ℕ × ℕ → ℂ := fun i =>
  ∫ z : ℝ × ℝ, (z.1:ℂ) ^ i.1 * (z.2:ℂ) ^ i.2 ∂(μ : Measure (ℝ × ℝ))
def xy (z : ℝ × ℝ) : ℂ := z.1 + (z.2:ℂ) * Complex.I

theorem box_moments (n : ℕ) (μ : ProbabilityMeasure (Box n)) (i : ℕ × ℕ) :
    powers (embed n μ) i =
      ∫ z : Box n, (z.val.1:ℂ) ^ i.1 * (z.val.2:ℂ) ^ i.2 ∂(μ : Measure (Box n)) := by
  rw [powers,embed,ProbabilityMeasure.toMeasure_map,integral_map measurable_subtype_coe.aemeasurable]
  apply Continuous.aestronglyMeasurable
  fun_prop

theorem continuous_powers (n : ℕ) : Continuous (powers ∘ embed n) := by
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,box_moments]
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (Filter.tendsto_id (x := 𝓝 μ))
    (mkOfCompact ⟨fun z : Box n => (z.val.1:ℂ) ^ i.1 * (z.val.2:ℂ) ^ i.2,by fun_prop⟩)

variable {n : ℕ} {μ ν : Measure (Box n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private def agree (μ ν : Measure (Box n)) (f : Box n → ℂ) :=
  ∀ p q : ℕ, ∫ z, f z * ((z.val.1:ℂ)^p * (z.val.2:ℂ)^q) ∂μ =
    ∫ z, f z * ((z.val.1:ℂ)^p * (z.val.2:ℂ)^q) ∂ν

private theorem next {f : Box n → ℂ} (cf : Continuous f) (h : agree μ ν f) (b : ℂ) :
    agree μ ν (fun z => f z * ((z.val.1:ℂ) + z.val.2*b)) := by
  intro p q
  have split (ρ : Measure (Box n)) [IsFiniteMeasure ρ] :
      (∫ z, f z * ((z.val.1:ℂ) + z.val.2*b) * ((z.val.1:ℂ)^p * (z.val.2:ℂ)^q) ∂ρ) =
      (∫ z, f z * ((z.val.1:ℂ)^(p+1) * (z.val.2:ℂ)^q) ∂ρ) +
      (∫ z, f z * ((z.val.1:ℂ)^p * (z.val.2:ℂ)^(q+1)) ∂ρ)*b := by
    rw [← integral_mul_const,← integral_add]
    · apply integral_congr_ae
      filter_upwards with z
      simp only [pow_succ]
      ring
    · exact (mkOfCompact (⟨fun z => f z * ((z.val.1:ℂ)^(p+1) * (z.val.2:ℂ)^q),
        by fun_prop⟩ : C(Box n,ℂ))).integrable ρ
    exact (mkOfCompact (⟨fun z => f z * ((z.val.1:ℂ)^p * (z.val.2:ℂ)^(q+1)) * b,
      by fun_prop⟩ : C(Box n,ℂ))).integrable ρ
  rw [split μ,split ν,h (p+1) q,h p (q+1)]

theorem powers_inj (n : ℕ) : Function.Injective (powers ∘ embed n) := by
  intro a b he
  let X : Box n →ᵇ ℂ := mkOfCompact ⟨fun z => xy z.val,by unfold xy; fun_prop⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_monomials (X := X)
  · intro x y h
    change xy x.val = xy y.val at h
    apply Subtype.ext
    apply Prod.ext
    · simpa [xy] using congrArg Complex.re h
    simpa [xy] using congrArg Complex.im h
  have all (p q : ℕ) : agree (a : Measure (Box n)) (b : Measure (Box n))
      (fun z => X z ^ p * star (X z) ^ q) := by
    induction p generalizing q with
    | zero =>
      induction q with
      | zero =>
        intro p q
        simpa [Function.comp_apply,box_moments] using congrFun he (p,q)
      | succ q ih =>
        have t := next (by fun_prop) ih (-Complex.I)
        have eq (z : Box n) : star (X z) = (z.val.1:ℂ) + z.val.2*(-Complex.I) := by
          change star (xy z.val) = _
          simp [xy]
        simp only [pow_succ,← mul_assoc,eq] at t ⊢
        exact t
    | succ p ih =>
      have t := next (by fun_prop) (ih q) Complex.I
      simp only [pow_succ,mul_right_comm _ (X _) (star _ ^ _)]
      exact t
  intro p q
  simpa using all p q 0 0

#print axioms powers_inj
end KiwiLean.S0005.Axis
