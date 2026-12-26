import KiwiLean.R404.DriveSmooth

/-! Pass a bounded continuous readout from a product space back
to the original physical field with a controlled exceptional set. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open BoundedContinuousFunction
local notation "crit" => siteLaw critical

theorem test_mean {m : ℕ} {Y : Config × (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)}
    (my : Measurable Y) (g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)
    (unit : ∀ x, g x ∈ Icc (0:ℝ) 1) {f : Config → ℝ}
    (mf : Measurable f) (small : ∀ ω, f ω ∈ Icc (0:ℝ) 1)
    {E : Set Config} (me : MeasurableSet E) {h : ℝ} (hp : 0 ≤ h)
    (near : ∀ ω ∉ E, ∀ z, |g (Y (ω,z)) - f ω| ≤ h) :
    |(∫ p, g (Y p) ∂source (Fin m)) - ∫ ω, f ω ∂crit| ≤ h + (crit).real E := by
  let W := source (Fin m)
  let c := E.indicator (fun _ => (1:ℝ))
  have lift (u : Config → ℝ) : (∫ p, u p.1 ∂W) = ∫ ω, u ω ∂crit := by
    unfold W source
    rw [integral_fun_fst,probReal_univ,one_smul]
  have ok {b : Config × (Fin m → ℝ) → ℝ} (mb : Measurable b)
      (bb : ∀ p, b p ∈ Icc (0:ℝ) 1) : Integrable b W :=
    Integrable.mono' (integrable_const 1) mb.aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (bb p).1];exact (bb p).2)
  have f1 : Integrable (fun p => f p.1) W := ok (mf.comp measurable_fst) (fun p => small p.1)
  have g1 : Integrable (fun p => g (Y p)) W := ok (g.continuous.measurable.comp my) (fun p => unit (Y p))
  have c1 : Integrable (fun p => c p.1) W := by
    apply ok (show Measurable (fun p : Config × (Fin m → ℝ) => c p.1) from
      (measurable_const.indicator me).comp measurable_fst)
    intro p
    by_cases mem : p.1 ∈ E <;> simp [c,mem]
  have err (p : Config × (Fin m → ℝ)) : ‖g (Y p) - f p.1‖ ≤ h + c p.1 := by
    rw [Real.norm_eq_abs]
    by_cases mem : p.1 ∈ E
    · rw [show c p.1 = 1 from indicator_of_mem mem _,abs_le]
      constructor <;> linarith only [hp,(unit (Y p)).1,(unit (Y p)).2,
        (small p.1).1,(small p.1).2]
    rw [show c p.1 = 0 from indicator_of_notMem mem _,add_zero]
    exact near _ mem _
  rw [← lift f,← integral_sub g1 f1,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (g1.sub f1).norm ((integrable_const h).add c1) err).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const h) c1,integral_const,probReal_univ,one_smul,lift c]
  unfold c
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]

#print axioms test_mean

end
end KiwiLean.R404.Triangular.Drive
