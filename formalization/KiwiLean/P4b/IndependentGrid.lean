import KiwiLean.P4b.GaussianModel
import KiwiLean.P4b.GaussianFactor

/-! The reference independent vector for the sparse-grid lower bound. -/
namespace KiwiLean.P4b.Gauss
open Real MeasureTheory ProbabilityTheory Set WithLp
noncomputable section

theorem normal_centered (ι : Type) [Fintype ι] [DecidableEq ι] :
    Centered (normal ι) (fun i j ↦ if i = j then 1 else 0) := by
  let e := EuclideanSpace.equiv ι ℝ
  have he : (normal ι).map e.symm = multivariateGaussian 0 (1 : Matrix ι ι ℝ) :=
    map_pi_eq_stdGaussian.trans multivariateGaussian_zero_one.symm
  have H : HasGaussianLaw e.symm (normal ι) := ⟨by fun_prop, by rw [he]; infer_instance⟩
  refine ⟨?_,?_,?_⟩
  · simpa only [e,ContinuousLinearEquiv.apply_symm_apply,id_eq] using! H.map_equiv_fun e
  · intro i
    have hh := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hh' := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [← hh.map_eq, integral_map hh.measurable.aemeasurable (by fun_prop)] at hh'
    exact hh'
  intro i j
  have hx := covariance_eval_multivariateGaussian (μ := 0)
    (show (1 : Matrix ι ι ℝ).PosSemidef from Matrix.PosSemidef.one) i j
  rw [← he,covariance_map_fun (by fun_prop) (by fun_prop) H.aemeasurable,Matrix.one_apply] at hx
  exact hx

def negMass := (gaussianReal 0 1).real (Iic 0)

theorem negMass_bounds : negMass ∈ Ioo (0:ℝ) 1 := by
  have ha := gaussianReal_absolutelyContinuous' 0 (one_ne_zero)
  have hlo : 0 < negMass := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    intro hz
    have hv := ha ((measureReal_eq_zero_iff).mp hz)
    simp at hv
  have hhi : 0 < (gaussianReal 0 1).real ((Iic 0)ᶜ) := by
    rw [compl_Iic]
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    intro hz
    have hv := ha ((measureReal_eq_zero_iff).mp hz)
    simp at hv
  rw [probReal_compl_eq_one_sub measurableSet_Iic] at hhi
  exact ⟨hlo, sub_pos.mp hhi⟩

theorem normal_orthant (n : ℕ) :
    Orthant id (normal (Fin n)) 0 = negMass ^ n := by
  have he : {x : Fin n → ℝ | id x ≤ 0} =
      univ.pi (fun _ : Fin n ↦ Iic (0:ℝ)) := by
    ext x
    simp [Pi.le_def]
  rw [Orthant,he,normal,Measure.real,Measure.pi_pi]
  simp [negMass,Measure.real]

#print axioms normal_centered
#print axioms normal_orthant
#print axioms negMass_bounds
end
end KiwiLean.P4b.Gauss
