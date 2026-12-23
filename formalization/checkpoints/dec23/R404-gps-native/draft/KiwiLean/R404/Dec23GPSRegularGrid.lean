import KiwiLean.R404.Dec23GPSFiniteReadFrontier
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Choose the assignment grid *after* fixing the annulus centers. No
absolute continuity, no uniform first moment, and no assertion that a
diffuse pivotal measure ignores an entire preassigned line. Normalizing
each finite measure first makes the annealed controlling measure finite;
a tiny deterministic translation then avoids all lines of all families. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace KiwiLean.R404.GPSRead
variable {Ω Z:Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

private def attenuate (m:FiniteMeasure Z):Measure Z:=((m:Measure Z) univ)⁻¹ • (m:Measure Z)

private theorem measurable_attenuate:Measurable (attenuate (Z:=Z)):=by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  change Measurable (fun m:FiniteMeasure Z=>((m:Measure Z) univ)⁻¹*(m:Measure Z) S)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).inv.mul ((Measure.measurable_coe hs).comp measurable_subtype_coe)

private theorem attenuate_le (m:FiniteMeasure Z):attenuate m univ≤1:=by
  change ((m:Measure Z) univ)⁻¹*((m:Measure Z) univ)≤1
  by_cases z:(m:Measure Z) univ=0
  · simp [z]
  · exact (ENNReal.inv_mul_cancel z (measure_ne_top _ _)).le

def annealedControl (μ:Measure Ω) (m:Ω→FiniteMeasure Z):Measure Z:=μ.bind (attenuate ∘ m)

theorem control_finite (μ:Measure Ω) [IsProbabilityMeasure μ] {m:Ω→FiniteMeasure Z} (hm:Measurable m):
    IsFiniteMeasure (annealedControl μ m):=by
  constructor
  rw [annealedControl,Measure.bind_apply MeasurableSet.univ (measurable_attenuate.comp hm).aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono (fun w=>attenuate_le (m w)))
  simp

theorem control_null (μ:Measure Ω) {m:Ω→FiniteMeasure Z} (hm:Measurable m) {S:Set Z} (ms:MeasurableSet S)
    (null:annealedControl μ m S=0):∀ᵐw ∂μ,(m w:Measure Z) S=0:=by
  rw [annealedControl,Measure.bind_apply ms (measurable_attenuate.comp hm).aemeasurable] at null
  have mf : Measurable (fun w=>attenuate (m w) S) := (Measure.measurable_coe ms).comp (measurable_attenuate.comp hm)
  have H := (lintegral_eq_zero_iff mf).mp (show (∫⁻w,attenuate (m w) S ∂μ)=0 from null)
  filter_upwards [H] with w h
  change ((m w:Measure Z) univ)⁻¹*(m w:Measure Z) S=0 at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [measure_ne_top])

/-- In particular take f(i,j)=coordinate_i - d*j, j integer. A single
translation then gives zero boundary mass for all cells, for every
fixed outer-circle pivotal measure, simultaneously almost surely. -/
theorem regular_random_grids {K:Type*} [Countable K] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (m:ℕ→Ω→FiniteMeasure Z) (hm:∀n,Measurable (m n))
    (f:K→Z→ℝ) (mf:∀k,Measurable (f k)) {a b:ℝ} (ab:a<b):
    ∃r∈Ioo a b,∀ᵐw ∂μ,∀n k,(m n w:Measure Z) {z|f k z=r}=0:=by
  let M:=fun n=>annealedControl μ (m n)
  have (n:ℕ):IsFiniteMeasure (M n):=control_finite μ (hm n)
  obtain ⟨r,rr,null⟩:=common_across_counts M (fun _=>f) (fun _=>mf) ab
  refine ⟨r,rr,ae_all_iff.mpr (fun n=>ae_all_iff.mpr (fun k=>?_))⟩
  exact control_null μ (hm n) ((mf k) (measurableSet_singleton r)) (null n k)

#print axioms regular_random_grids
end KiwiLean.R404.GPSRead
