import KiwiLean.R404.Dec23GPSFinitePoissonCloud
import KiwiLean.R404.Dec23GPSJointClockReadout
/-! Genuine continuum signed Cox construction on every finite time
partition. In each bin and for each sign, a Poisson sample count of
actual spatial points, independently conditional on the critical field
and unmarked pivotal measure. The joint Laplace limit below equates the
original mesh observable to the integral under this concrete law. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks
open GPSPoisson

variable {J Z : Type*} [Fintype J] [Nonempty Z] [MeasurableSpace Z] [TopologicalSpace Z] [OpensMeasurableSpace Z]
variable {T : ℝ} (B : ClockBins J T)

def ClockBins.width (j : J) : ℝ≥0 := ⟨B.stop j-B.start j,sub_nonneg.mpr (B.ordered j)⟩
def ClockBins.rowCloud (m : FiniteMeasure Z) : Measure (J→Cloud Z) := Measure.pi (fun j => actualCloud (B.width j • m))
def rowRead (φ : J→Z→ᵇℝ) (u : J→Cloud Z) : ℝ := ∏j,sampleRead (fun z => Real.exp (-φ j z)) (u j)

theorem ClockBins.row_kernel (m : FiniteMeasure Z) (φ : J→Z→ᵇℝ) (nn : ∀j z,0≤φ j z) :
    (∫u,rowRead φ u ∂B.rowCloud m)=Real.exp (-GPSBump.evaluate (B.bill φ nn) m) := by
  change (∫u : J→Cloud Z, ∏j, sampleRead (fun z => Real.exp (-φ j z)) (u j) ∂Measure.pi (fun j => actualCloud (B.width j • m)))=_
  rw [integral_fintype_prod_eq_prod (fun j => sampleRead (fun z => Real.exp (-φ j z)))]
  simp_rw [actual_cloud_laplace _ _ (nn _),FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
  rw [←Real.exp_sum,←Finset.sum_neg_distrib]
  congr 2
  change (∑j,(B.width j:ℝ)*(∫z,1-Real.exp (-φ j z) ∂(m:Measure Z)))=∫z,B.bill φ nn z ∂(m:Measure Z)
  simp_rw [B.bill_val]
  have I (j) : Integrable (fun z => (B.stop j-B.start j)*(1-Real.exp (-φ j z))) (m:Measure Z) :=
    ((deficit (φ j) (nn j)).integrable (μ:=(m:Measure Z))).const_mul _
  rw [integral_finsetSum Finset.univ (fun j _ => I j)]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

def ClockBins.signedCloud (m : FiniteMeasure Z) : Measure ((J→Cloud Z)×(J→Cloud Z)) :=
  (B.rowCloud m).prod (B.rowCloud m)

theorem ClockBins.signed_sample_kernel (m : FiniteMeasure Z) (φ ψ : J→Z→ᵇℝ) (nn : ∀j z,0≤φ j z) (mm : ∀j z,0≤ψ j z) :
    (∫uv,rowRead φ uv.1*rowRead ψ uv.2 ∂B.signedCloud m)=Real.exp (-(GPSBump.evaluate (B.bill φ nn+B.bill ψ mm) m)) := by
  haveI : IsProbabilityMeasure (B.rowCloud m) := by dsimp [rowCloud];infer_instance
  rw [signedCloud,integral_prod_mul (μ:=B.rowCloud m) (ν:=B.rowCloud m) (rowRead φ) (rowRead ψ),B.row_kernel _ _ nn,B.row_kernel _ _ mm,←Real.exp_add]
  congr 1
  change _= -(∫z,B.bill φ nn z+B.bill ψ mm z ∂(m:Measure Z))
  rw [integral_add ((B.bill φ nn).integrable (μ:=(m:Measure Z))) ((B.bill ψ mm).integrable (μ:=(m:Measure Z)))]
  ring

variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [OpensMeasurableSpace (X×FiniteMeasure Z)]

theorem joint_actual_poisson_cloud (S : ℕ→Finset Site) (r : ℕ→ℝ≥0)
    (r0 : Tendsto (fun n => (r n).val) atTop (𝓝 0)) (hT : 0≤T)
    (z : ℕ→Site→Z) (A : ℕ→Site→Set Config) (mA : ∀n i,MeasurableSet (A n i))
    (state : ℕ→Config→X) (ms : ∀n,Measurable (state n))
    (ν : ProbabilityMeasure (X × FiniteMeasure Z)) (weak : Tendsto (fun n =>
      criticalFieldLaw.map (fun w => (state n w,GPSBump.pivots (S n) (r n) (z n) (A n) w))) atTop (𝓝 ν))
    (H : X →ᵇ ℝ) (φ ψ : J→Z→ᵇℝ) (nn : ∀j y,0≤φ j y) (mm : ∀j y,0≤ψ j y) :
    Tendsto (fun n => observedSigned (fun w => H (state n w)) (S n)
      (B.stim (r n).property (A n) (z n) φ) (B.stim (r n).property (A n) (z n) ψ)) atTop
      (𝓝 (∫p,H p.1*(∫uv,rowRead φ uv.1*rowRead ψ uv.2 ∂B.signedCloud p.2) ∂(ν:Measure (X×FiniteMeasure Z)))) := by
  simp_rw [B.signed_sample_kernel _ _ _ nn mm]
  exact joint_clock_readout S r r0 hT B z A mA state ms ν weak H φ ψ nn mm

#print axioms joint_actual_poisson_cloud
end KiwiLean.R404.Triangular.GPSMarks
