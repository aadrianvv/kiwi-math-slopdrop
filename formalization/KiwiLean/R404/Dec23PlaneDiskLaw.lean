import KiwiLean.R404.Dec23UnrestrictedMicroGeometry
import KiwiLean.R404.TriangularMultipointLimitInputs
/-! Genuine finite-arity unbounded-plane scaling of ordinary point
connections from ordinary macroscopic disk/annulus laws. No cutoff on
the cluster, exclusion of the giant, or microscopic nonzero-tilt
connection limit is assumed. The disk-law input is explicitly retained. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

def GoodPlaneDiskRadii {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b δ ν : ℝ) : Prop :=
  ∃ α β : ℝ, 0 < β ∧ ∀ j,
    Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R ν b z ∩ radialLinks R δ z o)) atTop (𝓝 α) ∧
    Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R ν b z)) atTop (𝓝 β)

/-- The exact currently unproved SHORTCUTS/GPS interface: cofinally
many good b, then cofinally many good δ for each such b, then
cofinally many good ν. The two fixed-test limits must depend only
on the common limiting parameter and mark/scales, not the path. -/
def PlaneDiskLaw {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)  : Prop :=
  ∀ B > 0, ∃ b ∈ Ioo (0 : ℝ) B, ∀ D > 0, ∃ δ ∈ Ioo (0 : ℝ) D,
    ∀ N > 0, ∃ ν ∈ Ioo (0 : ℝ) N, GoodPlaneDiskRadii f b δ ν

theorem GoodPlaneDiskRadii.conditional_limit {ι σ : Type*} [Fintype ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {b δ ν : ℝ}
    (good : GoodPlaneDiskRadii f b δ ν) :
    ∃ a : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      ((siteLaw ((f j).p R))[|jointLocatedDiskArms R ν b z]).real (radialLinks R δ z o))
      atTop (𝓝 a) := by
  obtain ⟨u,v,hv,h⟩ := good
  refine ⟨u/v,fun j => ?_⟩
  have hh := (h j).1.div (h j).2 hv.ne'
  convert hh using 1
  funext R
  let μ := siteLaw ((f j).p R)
  let E := jointLocatedDiskArms R ν b z
  let P := radialLinks R δ z o
  have hm : MeasurableSet E := MeasurableSet.iInter (fun _ => measurableSet_openBetween _ _)
  change (μ[|E]).real P = μ.real (E ∩ P)/μ.real E
  simp only [measureReal_def,cond_apply hm,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]


#print axioms GoodPlaneDiskRadii.conditional_limit
end KiwiLean.R404.Triangular.PlaneFusion
