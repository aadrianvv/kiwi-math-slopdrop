import ScalarDiscSeries
import Mathlib.Analysis.Fourier.AddCircle
namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators ENNReal

theorem finite_fourier_square_le {T : ℝ} [Fact (0<T)] (f : C(AddCircle T,ℂ))
    (M : ℝ) (_hM : 0≤M) (hf : ∀ t, ‖f t‖≤M) (S : Finset ℤ) :
    ∑ i∈S, ‖fourierCoeff f i‖^2 ≤ M^2 := by
  let F := ContinuousMap.toLp (E:=ℂ) 2 (@haarAddCircle T _) ℂ f
  have H := hasSum_sq_fourierCoeff F
  simp_rw [show ∀ n : ℤ, fourierCoeff F n=fourierCoeff f n from fourierCoeff_toLp f] at H
  have Hf : ∀ᵐ t ∂(@haarAddCircle T _), F t = f t :=
    ContinuousMap.coeFn_toAEEqFun _ _
  have hI : (∫ t, ‖F t‖^2 ∂(@haarAddCircle T _)) ≤ M^2 := by
    have H' : (fun t => ‖F t‖^2) =ᵐ[@haarAddCircle T _] fun t => ‖f t‖^2 :=
      Hf.mono fun t ht => congrArg (fun z : ℂ => ‖z‖^2) ht
    rw [integral_congr_ae H']
    calc
      _ ≤ ∫ _t : AddCircle T, M^2 ∂(@haarAddCircle T _) :=
        integral_mono ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) (fun t => by change ‖f t‖^2≤M^2; gcongr; exact hf t)
      _ = _ := by simp
  exact (H.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (H.tsum_eq.le.trans hI)

noncomputable def fourierOnContinuous {T : ℝ} [Fact (0<T)] (n : ℤ) :
    C(AddCircle T,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierCoeff f n
      map_add' := fun f g => congrFun
        (fourierCoeff.add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n
      map_smul' := fun c f => fourierCoeff.const_smul f c n } 1 (by
        intro f
        change ‖fourierCoeff f n‖ ≤ _
        rw [one_mul,fourierCoeff]
        calc
          _ ≤ ‖f‖ * (@haarAddCircle T _).real Set.univ := norm_integral_le_of_norm_le_const ?_
          _ = _ := by simp
        filter_upwards with t
        rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
        exact ContinuousMap.norm_coe_le_norm f t)

@[simp] theorem fourierOnContinuous_apply {T : ℝ} [Fact (0<T)] (n : ℤ) (f : C(AddCircle T,ℂ)) :
    fourierOnContinuous n f = fourierCoeff f n := rfl

#print axioms finite_fourier_square_le
end KiwiLean.P3a
