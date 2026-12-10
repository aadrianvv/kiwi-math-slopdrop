import KiwiLean.Nill.Wave1_1TopVolume
import KiwiLean.Nill.Wave1_1EhrhartCoefficients

open Set MeasureTheory Polynomial
open scoped Pointwise InnerProductSpace PowerSeries Polynomial
namespace KiwiLean.Wave1_1

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype J] [Nonempty J]

noncomputable def W1_1_count_error_constant (d : ℕ) : ℝ :=
  max ((2:ℝ)^d * polytopeCountConstant d d * ((d:ℝ)+1)^d)
      (actualFaceCountConstant (d+1) 0 * (2*(d:ℝ)*(d+1)))

noncomputable def W1_1_local_error_constant (d : ℕ) : ℝ :=
  localProperCoeffConstant (d+1) * (2*(d:ℝ)*(d+1)) +
    W1_1_count_error_constant d * ((d:ℝ)+1) * (pow_one_sub_x_coeff_bound (d+1)).choose

set_option maxHeartbeats 1000000 in
theorem actual_local_ehrhart_width_asymptotic {d : ℕ}
    (b : OrthonormalBasis (Fin (d+1)) ℝ E) (A : Module.Basis (Fin (d+1)) ℝ E)
    (v : J → E) (hA : ∀ j, v j ∈ Submodule.span ℤ (range A))
    (hS : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    [Fintype (exposedFaceSet (convexHull ℝ (range v)))]
    {w : ℝ} (hw : 0 < w) (hb : polytopeCountConstant (d+1) (d+1) ≤ w)
    (hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), w ≤ ⟪u,y-z⟫_ℝ) :
    ∀ j ≤ d+1,
      |(actualLocalEhrhart A (convexHull ℝ (range v))).coeff j /
          relativeLatticeVolume A (convexHull ℝ (range v)) - (shiftedEulerian (d+1)).coeff j| ≤
        W1_1_local_error_constant (d+1)/w := by
  classical
  let P := convexHull ℝ (range v)
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  let V := relativeLatticeVolume A P
  let K := polytopeCountConstant (d+1) (d+1)
  let N := d+2
  let m := d+1
  let B := (pow_one_sub_x_coeff_bound N).choose
  let C : ℝ := 2*((m:ℝ))*(m+1)
  let M := W1_1_count_error_constant m
  let L (n : ℕ) : ℝ := ambientCount A P n
  have hL (n : ℕ) : L n = latticePointCount A ((n:ℝ) • P) := rfl
  have hAj : range v ⊆ Submodule.span ℤ (range A) := by rintro _ ⟨i,rfl⟩; exact hA i
  have hV : 0 < V := relativeLatticeVolume_pos A v hS
  have hnP : P.Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
  have hm : Module.finrank ℝ E = m := by rw [Module.finrank_eq_card_basis A,Fintype.card_fin]
  have hsP : vectorSpan ℝ P = ⊤ := hS
  have hr : exposedFaceRank P = N := by
    rw [exposedFaceRank,ite_eq_left hnP,hsP,finrank_top,hm]
  obtain ⟨T,hT⟩ := top_chart_of_width A v hA hS w hwidth
  have hVol : actualFaceVolume A (finite_range v) hAj Q = V := by
    have hd : exposedFaceRank (Q : Set E)-1 = m := by change exposedFaceRank P - 1 = m; omega
    have H := actualFaceVolume_eq_of_model A (finite_range v) hAj Q hnP
      (hd.symm ▸ T.model)
    exact H.trans ((vol_cast hd.symm T.model).trans (top_model_vol_eq b A v hA hS T.model))
  have hCform : 2*((d:ℝ)+1)*((d:ℝ)+2) = C := by dsimp [C,m]; push_cast; ring
  have hTop : (∑ G ∈ primalFaceCovers P Q, actualFaceVolume A (finite_range v) hAj G) ≤
      C/w * actualFaceVolume A (finite_range v) hAj Q := by
    have H := actualFaceVolume_facet_sum (finite_range v) A hAj Q hr T w hw hT
    rwa [hCform] at H
  have hzV := top_face_inverse_volume (finite_range v) A hAj hnP hr (by omega) (C/w) hTop
  rw [hVol] at hzV
  have hK : 0 ≤ K := by dsimp [K,polytopeCountConstant]; positivity
  have hM : 0 ≤ M := (mul_nonneg (mul_nonneg (by positivity) hK) (by positivity)).trans
    (le_max_left _ _)
  have hErr (n : ℕ) (hn : n ≤ m) : |L n / V - (n:ℝ)^m| ≤ M/w := by
    by_cases h0 : n=0
    · subst n
      have hl : L 0 = 1 := by
        unfold L ambientCount
        rw [Nat.cast_zero,zero_smul_set hnP]
        let U := {x : Submodule.span ℤ (range A) // (x:E) ∈ ({0}:Set E)}
        have : Unique U := ⟨⟨⟨0,rfl⟩⟩,fun x => Subtype.ext (Subtype.ext x.property)⟩
        change (Nat.card U:ℝ) = 1
        simp
      rw [hl,Nat.cast_zero,zero_pow (by dsimp [m]; omega),sub_zero,abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ hV).mpr
      apply hzV.trans
      rw [← mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hw.le) hV.le
    · have hp : 0 < n := Nat.pos_of_ne_zero h0
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp
      have hbig : polytopeCountConstant (Fintype.card (Fin m)) (Module.finrank ℝ E) ≤ (n:ℝ)*w := by
        rw [Fintype.card_fin,hm]
        exact hb.trans (by nlinarith)
      have H := actual_width_count_dilate b A v hS hw hwidth n hp hbig
      rw [Fintype.card_fin,hm,← hL] at H
      change |L n / ((n:ℝ)^m*V) - 1| ≤ (2:ℝ)^m*(K/((n:ℝ)*w)) at H
      have hvn : 0 < (n:ℝ)^m := by positivity
      have he : L n/V-(n:ℝ)^m = (n:ℝ)^m*(L n/((n:ℝ)^m*V)-1) := by
        field_simp
      rw [he,abs_mul,abs_of_nonneg hvn.le]
      refine (mul_le_mul_of_nonneg_left H hvn.le).trans ?_
      have hKV : K/((n:ℝ)*w) ≤ K/w :=
        div_le_div_of_nonneg_left hK hw (by nlinarith)
      have hnm : (n:ℝ)^m ≤ ((m:ℝ)+1)^m := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact (show (n:ℝ) ≤ m by exact_mod_cast hn).trans (by linarith)
      calc
        _ ≤ ((m:ℝ)+1)^m*((2:ℝ)^m*(K/w)) :=
          mul_le_mul hnm (mul_le_mul_of_nonneg_left hKV (by positivity))
            (by positivity) (by positivity)
        _ = ((2:ℝ)^m*K*((m:ℝ)+1)^m)/w := by ring
        _ ≤ M/w := div_le_div_of_nonneg_right (le_max_left _ _) hw.le
  intro j hj
  have ho := ehrhart_coefficients_close m j L V (M/w) (fun n h => hErr n (h.trans hj))
  have hO : ((ordinaryNumerator A P : ℝ[X]) : ℝ⟦X⟧) = ehrhartNumeratorSeries m L := by
    have H := ordinaryNumerator_exact_of_face A (finite_range v) hAj Q.property hnP
    have he : exposedFaceRank P = m+1 := hr
    rw [he,mul_comm] at H
    exact H
  rw [← hO,Polynomial.coeff_coe] at ho
  have hOrd : |(ordinaryNumerator A P).coeff j/V-(shiftedEulerian m).coeff j| ≤
        M/w*((m:ℝ)+1)*B := by
    apply ho.trans
    have H : (∑ ij ∈ Finset.antidiagonal j, |PowerSeries.coeff ij.1 ((1-PowerSeries.X : ℝ⟦X⟧)^(m+1))|) ≤
        ((m:ℝ)+1)*B := by
      calc
        _ ≤ ∑ _ij ∈ Finset.antidiagonal j, B := by
          apply Finset.sum_le_sum
          intro ij hij
          have hi := Finset.mem_antidiagonal.mp hij
          exact (pow_one_sub_x_coeff_bound N).choose_spec.2 _ le_rfl _ (by omega)
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj)
            (zero_le_one.trans (pow_one_sub_x_coeff_bound N).choose_spec.1)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (div_nonneg hM hw.le)
  have hP := (actualLocalEhrhart_proper_coeff_bound (finite_range v) A hAj N hr.le).2
    (C/w) hTop j (by omega)
  rw [hVol] at hP
  change |(actualLocalEhrhart A P).coeff j/V-(shiftedEulerian m).coeff j| ≤ _
  calc
    _ ≤ |(actualLocalEhrhart A P).coeff j/V-(ordinaryNumerator A P).coeff j/V| +
        |(ordinaryNumerator A P).coeff j/V-(shiftedEulerian m).coeff j| := abs_sub_le _ _ _
    _ ≤ localProperCoeffConstant N * (C/w) + M/w*((m:ℝ)+1)*B := by
      apply add_le_add _ hOrd
      rw [← sub_div,abs_div,abs_of_nonneg hV.le]
      exact (div_le_iff₀ hV).mpr hP
    _ = W1_1_local_error_constant m/w := by
      unfold W1_1_local_error_constant
      dsimp only [C,M,B,N,m]
      ring

#print axioms actual_local_ehrhart_width_asymptotic
end KiwiLean.Wave1_1
