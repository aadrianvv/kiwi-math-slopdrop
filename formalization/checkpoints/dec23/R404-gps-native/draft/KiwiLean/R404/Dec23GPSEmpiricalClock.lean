import KiwiLean.R404.Dec23GPSPoissonOccupancy
import KiwiLean.R404.Dec23GPSConditionalMarks
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Exact law of the retained-site exponential first clocks from the *same*
finite Poisson sampler as used by the unmarked continuum transfer. Any
different time horizon may be prescribed at every spatial vertex. This
is the key distinction between hitting a location by time t and counting
all arrivals there; no bin independence for one exponential switch is presumed. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {I Z:Type*} [Fintype I] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z]

def spatial (a:ℝ≥0) (z:I→Z):FiniteMeasure Z:=a • ∑i, GPSBump.atom (z i)
def timed (m:FiniteMeasure Z):FiniteMeasure (Z×Bias):=m.prod ⟨volume,inferInstance⟩
def siteCell (z:I→Z) (τ:I→Bias) (i:I):Set (Z×Bias):={z i} ×ˢ Iic (τ i)
def limitFlag (z:I→Z) (τ:I→Bias) (c:Cloud (Z×Bias)) : I→Bool:=occupancy (siteCell z τ) c
def realFlag (a:ℝ≥0) (τ:I→Bias) (u:I→Bias) (i:I):Bool:=
  threshold (activatedBias a (τ i) a.property (τ i).property.1) (u i)

omit [Fintype I] [Nonempty Z] in
theorem siteCell_meas (z:I→Z) (τ:I→Bias) (i:I):MeasurableSet (siteCell z τ i):=
  (measurableSet_singleton _).prod measurableSet_Iic

omit [Fintype I] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Nonempty Z] in
theorem siteCell_disjoint {z:I→Z} (inject:Injective z) (τ:I→Bias):Pairwise (Disjoint on siteCell z τ):=by
  intro i j ne
  exact disjoint_left.mpr fun p pi pj=>ne (inject ((show p.1=z i from pi.1).symm.trans pj.1))

omit [Nonempty Z] in
theorem spatial_atom (a:ℝ≥0) {z:I→Z} (inject:Injective z) (i:I):
    (spatial a z:Measure Z).real {z i}=a.val:=by
  classical
  rw [spatial,FiniteMeasure.toMeasure_smul,measureReal_nnreal_smul_apply,FiniteMeasure.toMeasure_sum]
  have h:(∑j:I,((GPSBump.atom (z j)):Measure Z)) {z i}=1:=by
    rw [Measure.finsetSum_apply, Finset.sum_eq_single i]
    · simp [GPSBump.atom,Measure.dirac_apply' _ (measurableSet_singleton _)]
    · intro j _ ne
      have n:z j∉({z i}:Set Z):=fun eq=>ne (inject eq)
      simp [GPSBump.atom,Measure.dirac_apply' _ (measurableSet_singleton _),n]
    · simp
  rw [measureReal_def,h,ENNReal.toReal_one,mul_one]
  rfl

omit [Nonempty Z] in
theorem timed_cell (a:ℝ≥0) {z:I→Z} (inject:Injective z) (τ:I→Bias) (i:I):
    (timed (spatial a z):Measure (Z×Bias)).real (siteCell z τ i)=a.val*(τ i).val:=by
  change ((spatial a z:Measure Z).prod (volume:Measure Bias)).real ({z i} ×ˢ Iic (τ i))=_
  rw [measureReal_prod_prod,spatial_atom a inject,measureReal_def,unitInterval.volume_Iic,
    ←unitInterval.coe_toNNReal (τ i),ENNReal.ofReal_coe_nnreal,ENNReal.coe_toReal]

theorem heterogeneous_flags (a:ℝ≥0) {z:I→Z} (inject:Injective z) (τ:I→Bias) :
    (actualCloud (timed (spatial a z))).map (limitFlag z τ)=
      (Measure.pi (fun _:I=>(volume:Measure Bias))).map (realFlag a τ) := by
  let p:=fun i=>activatedBias a (τ i) a.property (τ i).property.1
  have P (i:I):hitPriority (timed (spatial a z)) (siteCell z τ i)=p i:=by
    apply Subtype.ext;change 1-Real.exp (-_)=1-Real.exp (-_)
    rw [timed_cell a inject];rfl
  change (actualCloud (timed (spatial a z))).map (occupancy (siteCell z τ))=_
  rw [poisson_cell_bits _ _ (siteCell_meas z τ) (siteCell_disjoint inject τ)]
  change _=(Measure.pi _).map (fun u i=>threshold (p i) (u i))
  rw [Measure.pi_map_pi (fun i=>(measurable_threshold (p i)).aemeasurable)]
  simp_rw [P,(measurePreserving_threshold _).map_eq]

#print axioms timed_cell
#print axioms heterogeneous_flags
end KiwiLean.R404.GPSPoisson
