import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KiwiLean.R404.DriveUnpad

/-! Convergence in distribution for exact continuation increments.
The real clock read from the final domain determines each unused time. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open WithLp ProbabilityTheory
variable {ι : Type} [Fintype ι]

def source (ι : Type) [Fintype ι] :=
  (siteLaw critical).prod (Measure.pi (fun _ : ι => gaussianReal 0 1))

instance : IsProbabilityMeasure (source ι) := by unfold source;infer_instance

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, Plan (U n) (ε n) K A M b) (fin : ∀ n, (U n).Finite)

omit [Fintype ι] in
theorem measured {V : Set Site} {e : ℝ} (Q : Plan V e K A M b)
    (fv : V.Finite) (s t : ι → ℝ) : Measurable (continued Q s t) := by
  have x (a : ℝ) : Measurable (fun ω => driver Q ω a) :=
    (sample_measurable Q a (fun _ _ => 1) fv).fst
  have y (a b : ℝ) : Measurable (fun ω => residual Q ω a b) := by
    apply finite_local_measurable fv
    intro ω ν he
    simp only [residual,time,Q.locality V.ncard ω ν he]
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  exact (((x _).sub (x _)).comp measurable_fst).add
    (((measurable_const.mul ((y _ _).comp measurable_fst)).sqrt).mul
      ((measurable_pi_apply i).comp measurable_snd))

theorem remove_padding (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    {T : ℝ} {s t : ι → ℝ} (sp : ∀ i, 0 ≤ s i)
    (st : ∀ i, s i ≤ t i) (tt : ∀ i, t i ≤ T)
    (inc : Tendsto (increments P fin T s t) atTop
      (𝓝 (independent (fun i => t i - s i)))) :
    TendstoInDistribution (fun n => continued (P n) s t) atTop id
      (fun _ => source ι) (independent (fun i => t i - s i)) := by
  let X := fun n => padded (P n) T s t
  let Y := fun n => continued (P n) s t
  have xm (n) : Measurable (X n) := jointly_measurable
    (fun _ => sample_measurable _ _ _ (fin n)) _
  have ym (n) : Measurable (Y n) := measured (P n) (fin n) s t
  have weak : TendstoInDistribution X atTop id (fun _ => source ι)
      (independent (fun i => t i - s i)) := by
    refine ⟨fun n => (xm n).aemeasurable,measurable_id.aemeasurable,?_⟩
    have e (q : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        (⟨(q:Measure _).map id,inferInstance⟩ : ProbabilityMeasure _) = q :=
      Subtype.ext Measure.map_id
    rw [e]
    exact inc
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y id weak _ (fun n => (ym n).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => ((ym n).sub (xm n)).aestronglyMeasurable)
  refine .of_forall fun p => ?_
  suffices a : Tendsto (fun n i => Y n p i-X n p i) atTop (𝓝 (0 : ι → ℝ)) by
    exact ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto _).comp a
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun n => padding (P n) i (sp i) (st i) (tt i) p)
    (by simpa using (tiny.const_mul 5).mul_const |p.2 i|)

#print axioms remove_padding

end
end KiwiLean.R404.Triangular.Drive
