import KiwiLean.S0006.GaussianGramLaw
import KiwiLean.S0006.AngularFullRank
import KiwiLean.S0006.ChiMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact spherical inverse Gram diagonal expectation, by de-normalizing
a genuine iid spherical-column matrix with independent chi radii. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

lemma inverseGramQ_single_eq_diag [DecidableEq J] (w : J→EuclideanSpace ℝ I) (i : J) :
    inverseGramQ w (Pi.single i (1:ℝ)) = (Matrix.gram ℝ w)⁻¹ i i := by
  rw [inverseGramQ,single_one_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply]


theorem gaussianGram_single_mean {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    (∫ w, inverseGramQ w (Pi.single i (1:ℝ)) ∂gaussianColumns I (Fin (k+1))) =
      (((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ := by
  let h := EuclideanSpace.single i (1:ℝ)
  let μ := gaussianColumns I (Fin (k+1))
  let ν := chiSquaredLaw (Fintype.card I-k:ℕ)
  let e := (Pi.single i (1:ℝ) : Fin (k+1)→ℝ)
  have hm : 2<((Fintype.card I-k:ℕ):ℝ) := by exact_mod_cast (show 2<Fintype.card I-k by omega)
  have eqh : (fun j => h j)=e := rfl
  have H := gaussian_inverseGramQ_law (I:=I) (k:=k) (by omega) h
  have hn : ‖h‖=1 := by simp [h,PiLp.norm_single]
  rw [eqh,hn] at H
  simp only [one_pow,one_mul] at H
  have H' : μ.map (fun w => inverseGramQ w e) = ν.map (fun t => t⁻¹) := H
  calc _ = ∫ y, (id y : ℝ) ∂(μ.map (fun w => inverseGramQ w e)) :=
         (integral_map (measurable_inverseGramQ (F:=EuclideanSpace ℝ I) e).aemeasurable measurable_id.aestronglyMeasurable).symm
       _ = ∫ y, (id y : ℝ) ∂(ν.map (fun t => t⁻¹)) := by rw [H']
       _ = _ := by
         rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ=>t⁻¹) ν) measurable_id.aestronglyMeasurable]
         exact chiSquared_inverse_moment hm

theorem sphericalGram_diagonal_mean {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    (∫ w : Fin (k+1)→EuclideanSpace ℝ I, (Matrix.gram ℝ w)⁻¹ i i ∂gaussDirectionColumns I (Fin (k+1))) =
      ((Fintype.card I:ℝ)-2)/(((Fintype.card I-k:ℕ):ℝ)-2) := by
  let J := Fin (k+1)
  let e := (Pi.single i (1:ℝ) : J→ℝ)
  let W := gaussDirectionColumns I J
  let V := chiRadiusSqColumns I J
  let Q := fun w : J→EuclideanSpace ℝ I => inverseGramQ w e
  have hQ : Measurable Q := measurable_inverseGramQ e
  have hm : (2:ℝ)<Fintype.card I := by exact_mod_cast (show 2<Fintype.card I by omega)
  have hdiag : (∫ w, Q w ∂gaussianColumns I J) = (((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ :=
    gaussianGram_single_mean hk i
  have hr : (∫ r : J→ℝ, (r i)⁻¹ ∂V) = ((Fintype.card I:ℝ)-2)⁻¹ :=
    (integral_comp_eval (μ:=fun _ : J => chiSquaredLaw (Fintype.card I)) (i:=i)
      (f:=fun t : ℝ=> t⁻¹) (by fun_prop)).trans (chiSquared_inverse_moment hm)
  have hpos : ∀ᵐ p ∂W.prod V, ∀ j, 0<p.2 j :=
    (measurePreserving_snd (μ:=W) (ν:=V)).quasiMeasurePreserving.ae
      (chiRadiusSqColumns_pos (I:=I) (J:=J))
  have hre : (fun p => Q (rebuildGauss p)) =ᵐ[W.prod V] (fun p => Q p.1 * (p.2 i)⁻¹) := by
    filter_upwards [hpos] with p hp
    change inverseGramQ (fun j => Real.sqrt (p.2 j) • p.1 j) e = _
    rw [inverseGramQ_scale_columns _ e _ (fun j => (Real.sqrt_pos.mpr (hp j)).ne')]
    have he : (fun j => e j / Real.sqrt (p.2 j)) = (Real.sqrt (p.2 i))⁻¹ • e := by
      funext j
      by_cases hj : j=i
      · subst j; simp [e,one_div]
      · have hz : e j = 0 := by
          change (Pi.single i (1:ℝ) : Fin (k+1) → ℝ) j=0
          exact Pi.single_eq_of_ne (M:=fun _ : Fin (k+1) => ℝ) hj 1
        change e j / Real.sqrt (p.2 j) = (Real.sqrt (p.2 i))⁻¹ * e j
        rw [hz,zero_div,mul_zero]
    rw [he,inverseGramQ_smul_vector,inv_pow,Real.sq_sqrt (hp i).le,mul_comm]
  have hfac : (∫ w, Q w ∂W)*((Fintype.card I:ℝ)-2)⁻¹=(((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ := by
    rw [← hr,←integral_prod_mul,←integral_congr_ae hre]
    rw [← gaussianColumns_reconstruction (I:=I) (J:=J),
      integral_map rebuildGauss_measurable.aemeasurable hQ.aestronglyMeasurable] at hdiag
    exact hdiag
  change (∫ w : J→EuclideanSpace ℝ I, (Matrix.gram ℝ w)⁻¹ i i ∂W) = _
  simp_rw [← inverseGramQ_single_eq_diag]
  change (∫ w, Q w ∂W)=_
  calc
    _ = ((∫ w, Q w ∂W)*((Fintype.card I:ℝ)-2)⁻¹)*((Fintype.card I:ℝ)-2) := by
      rw [mul_assoc,inv_mul_cancel₀ (show (Fintype.card I:ℝ)-2≠0 by linarith),mul_one]
    _ = _ := by rw [hfac,div_eq_mul_inv,mul_comm]


theorem sphericalGram_diagonal_integrable {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    Integrable (fun w : Fin (k+1)→EuclideanSpace ℝ I => (Matrix.gram ℝ w)⁻¹ i i)
      (gaussDirectionColumns I (Fin (k+1))) := by
  apply Integrable.of_integral_ne_zero
  rw [sphericalGram_diagonal_mean hk i]
  apply div_ne_zero
  · apply sub_ne_zero.mpr; exact_mod_cast (show Fintype.card I ≠ 2 by omega)
  · apply sub_ne_zero.mpr; exact_mod_cast (show Fintype.card I-k ≠ 2 by omega)

theorem sphericalGram_trace_integrable {k : ℕ} (hk : k+2 < Fintype.card I) :
    Integrable (fun w : Fin (k+1)→EuclideanSpace ℝ I => ∑ i, (Matrix.gram ℝ w)⁻¹ i i)
      (gaussDirectionColumns I (Fin (k+1))) :=
  integrable_finsetSum _ (fun i _ => sphericalGram_diagonal_integrable hk i)

theorem sphericalGram_trace_mean {k : ℕ} (hk : k+2 < Fintype.card I) :
    (∫ w : Fin (k+1)→EuclideanSpace ℝ I, (∑ i, (Matrix.gram ℝ w)⁻¹ i i) ∂gaussDirectionColumns I (Fin (k+1))) =
      (k+1:ℝ)*(((Fintype.card I:ℝ)-2)/(((Fintype.card I-k:ℕ):ℝ)-2)) := by
  rw [integral_finsetSum _ (fun i _ => sphericalGram_diagonal_integrable hk i)]
  simp [sphericalGram_diagonal_mean hk]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.sphericalGram_diagonal_mean
#print axioms KiwiLean.S0006.sphericalGram_trace_mean
