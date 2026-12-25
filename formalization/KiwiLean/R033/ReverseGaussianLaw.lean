import KiwiLean.R033.ReversePrefixLaw
import KiwiLean.P4b.GaussianFactor
import Mathlib.MeasureTheory.Constructions.Projective

/-! Exact equality of continuous-path laws from a common Gaussian
covariance. No assumptions on the sample spaces are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem centered_grid_unique {ι : Type} [Fintype ι] {A : ι → ι → ℝ}
    {μ ν : Measure (ι → ℝ)} (u : Centered μ A) (v : Centered ν A) : μ = ν := by
  let e := EuclideanSpace.equiv ι ℝ
  have law {P : Measure (ι → ℝ)} (h : Centered P A) :
      HasGaussianLaw e.symm P := h.law.map_equiv_fun e.symm
  have cen {P : Measure (ι → ℝ)} (h : Centered P A) :
      (∫ x, x ∂P.map e.symm) = 0 := by
    have mean : (∫ x, x ∂P) = 0 := by
      ext i
      rw [eval_integral (fun i => h.int i)]
      exact h.mean i
    rw [integral_map (law h).aemeasurable (by fun_prop)]
    exact (e.symm.toContinuousLinearMap.integral_comp_comm h.law.integrable).trans
      ((congrArg e.symm mean).trans (map_zero _))
  have cov {P : Measure (ι → ℝ)} (h : Centered P A) (x y : EuclideanSpace ℝ ι) :
      covarianceBilin (P.map e.symm) x y = ∑ i, ∑ j, x i * y j * A i j := by
    let _ := h.law.isProbabilityMeasure
    have E := covarianceBilin_apply_pi (X := fun i (z : ι → ℝ) => z i) h.lp x y
    simp only [h.covar,mul_comm] at E ⊢
    exact E
  let _ := (law u).isGaussian_map
  let _ := (law v).isGaussian_map
  have eq : μ.map e.symm = ν.map e.symm := by
    apply IsGaussian.ext
    · exact (cen u).trans (cen v).symm
    ext x y
    exact (cov u x y).trans (cov v x y).symm
  have he := congrArg (Measure.map e) eq
  simpa only [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    e.self_comp_symm,Measure.map_id] using he

def PathLaw.path {K : ℝ → ℝ → ℝ} (L : PathLaw K) (z : L.Ω) : C(ℝ,ℝ) :=
  ⟨fun t => L.X t z,L.cont z⟩

theorem PathLaw.path_meas {K : ℝ → ℝ → ℝ} (L : PathLaw K) : Measurable L.path :=
  ContinuousMap.measurable_iff_eval.mpr L.meas

theorem PathLaw.path_law_unique {K : ℝ → ℝ → ℝ} (L R : PathLaw K) :
    L.μ.map L.path = R.μ.map R.path := by
  let p := fun w : C(ℝ,ℝ) => ⇑w
  have mp : Measurable p := Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)
  have eq : (L.μ.map L.path).map p = (R.μ.map R.path).map p := by
    rw [Measure.map_map mp L.path_meas,Measure.map_map mp R.path_meas]
    let P (J : Finset ℝ) := (R.μ.map (p ∘ R.path)).map J.restrict
    refine IsProjectiveLimit.unique (α := fun _ : ℝ => ℝ) (P := P) ?_ (fun _ => rfl)
    intro J
    unfold P
    rw [Measure.map_map (by fun_prop) (mp.comp L.path_meas),
      Measure.map_map (by fun_prop) (mp.comp R.path_meas)]
    exact centered_grid_unique (L.grid fun i : J => i.val) (R.grid fun i : J => i.val)
  ext1 B hB
  obtain ⟨S,hS,e⟩ := (MeasurableEquiv.continuousMapToFun ℝ ℝ).symm.measurable hB
  have E : p ⁻¹' S = B := congrArg ((MeasurableEquiv.continuousMapToFun ℝ ℝ) ⁻¹' ·) e
  rw [← E, ← Measure.map_apply mp hS,eq,Measure.map_apply mp hS]

#print axioms PathLaw.path_law_unique
end KiwiLean.R033
