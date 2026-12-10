import KiwiLean.Nill.Wave1_1StandardSmallCounts

open Set Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

noncomputable def actualFaceCountConstant (N D : ℕ) : ℝ :=
  1 + ∑ d ∈ Finset.range (N+1), (standard_model_small_count_cap d D).choose

/-- A single dimension bound controls the count of each small dilation
uniformly over the actual lattice faces. -/
theorem ambient_face_small_count_cap {S : Set E} (hS : S.Finite)
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (N D : ℕ) (hN : exposedFaceRank (convexHull ℝ S) ≤ N) :
    1 ≤ actualFaceCountConstant N D ∧
    ∀ (F : exposedFaceSet (convexHull ℝ S)), (F:Set E).Nonempty →
      ∀ n ≤ D, (ambientCount A F n:ℝ) ≤ actualFaceCountConstant N D * actualFaceVolume A hS hA F := by
  classical
  let c (d : ℕ) := (standard_model_small_count_cap d D).choose
  have hc (d : ℕ) : 0 < c d := (standard_model_small_count_cap d D).choose_spec.1
  have hc' (d : ℕ) {count : ℕ → ℕ} (M : StandardLatticeModel d count) (n : ℕ) (hn : n ≤ D) :
      (count n:ℝ) ≤ c d * M.vol := (standard_model_small_count_cap d D).choose_spec.2 M n hn
  have hs : 0 ≤ ∑ d ∈ Finset.range (N+1), c d := Finset.sum_nonneg fun d _ => (hc d).le
  change 1 ≤ 1+∑ d ∈ Finset.range (N+1), c d ∧ _
  refine ⟨by linarith,?_⟩
  intro F hn n hh
  let d := exposedFaceRank (F : Set E)-1
  have hd : d ≤ N := (Nat.sub_le ..).trans ((exposedFaceRank_le_top F.property).trans hN)
  let T := Classical.choice (actual_face_standard_chart A hS hA F.property hn)
  have hb := (hc' d) T.model n hh
  have hvol : T.model.vol = actualFaceVolume A hS hA F :=
    (actualFaceVolume_eq_of_model A hS hA F hn T.model).symm
  rw [hvol] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (actualFaceVolume_nonneg A hS hA F)
  have H := Finset.single_le_sum (f := c) (fun i _ => (hc i).le) (Finset.mem_range.mpr (show d < N+1 by omega))
  change c d ≤ 1+∑ i ∈ Finset.range (N+1), c i
  linarith

/-- Absolute bound for the fixed binomial coefficients in the numerator. -/
theorem pow_one_sub_x_coeff_bound (N : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ r ≤ N, ∀ k ≤ N,
      |PowerSeries.coeff k ((1-(PowerSeries.X : ℝ⟦X⟧))^r)| ≤ B := by
  let a (p : ℕ × ℕ) := |PowerSeries.coeff p.2 ((1-(PowerSeries.X : ℝ⟦X⟧))^p.1)|
  let S := (Finset.range (N+1)) ×ˢ (Finset.range (N+1))
  refine ⟨1+∑ p ∈ S, a p,?_,?_⟩
  · have H : 0 ≤ ∑ p ∈ S, a p := Finset.sum_nonneg fun p _ => abs_nonneg _
    linarith
  · intro r hr k hk
    have hm : (r,k) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    have H := Finset.single_le_sum (f := a) (fun p _ => abs_nonneg _) hm
    change a (r,k) ≤ _
    linarith

noncomputable def ordinaryNumeratorConstant (N : ℕ) : ℝ :=
  (N+1:ℝ) * actualFaceCountConstant N N * (pow_one_sub_x_coeff_bound N).choose

theorem ordinaryNumerator_uniform_bound {S : Set E} (hS : S.Finite)
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (N : ℕ) (hN : exposedFaceRank (convexHull ℝ S) ≤ N) :
    1 ≤ ordinaryNumeratorConstant N ∧ ∀ (F : exposedFaceSet (convexHull ℝ S)) j,
      |(ordinaryNumerator A F).coeff j| ≤ ordinaryNumeratorConstant N * actualFaceVolume A hS hA F := by
  classical
  let B := (pow_one_sub_x_coeff_bound N).choose
  have hB : 1 ≤ B := (pow_one_sub_x_coeff_bound N).choose_spec.1
  have hB' := (pow_one_sub_x_coeff_bound N).choose_spec.2
  let K := actualFaceCountConstant N N
  obtain ⟨hK,hK'⟩ := ambient_face_small_count_cap hS A hA N N hN
  let C := (N+1:ℝ)*K*B
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (by linarith : 0 ≤ K-1) (by linarith : 0 ≤ B-1)]
  change 1 ≤ C ∧ ∀ (F : exposedFaceSet (convexHull ℝ S)) j, |(ordinaryNumerator A F).coeff j| ≤ C * actualFaceVolume A hS hA F
  refine ⟨hC,?_⟩
  intro F j
  by_cases hn : (F : Set E).Nonempty
  · have hr := (exposedFaceRank_le_top F.property).trans hN
    by_cases hj : j < exposedFaceRank (F : Set E)
    · have hJ : j ≤ N := hj.le.trans hr
      rw [ordinaryNumerator,ite_eq_left hn,PowerSeries.coeff_trunc,ite_eq_left hj,PowerSeries.coeff_mul]
      let V := actualFaceVolume A hS hA F
      have hv : 0 ≤ V := actualFaceVolume_nonneg A hS hA F
      calc
        _ ≤ ∑ p ∈ Finset.antidiagonal j, |PowerSeries.coeff p.1 (countSeries A F) *
          PowerSeries.coeff p.2 ((1-PowerSeries.X)^exposedFaceRank (F : Set E))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.antidiagonal j, K * V * B := by
          apply Finset.sum_le_sum
          intro p hp
          have hs := Finset.mem_antidiagonal.mp hp
          have ha : p.1 ≤ N := by omega
          have hb : p.2 ≤ N := by omega
          rw [abs_mul]
          have hcoef : PowerSeries.coeff p.1 (countSeries A F) = (ambientCount A F p.1:ℝ) :=
            PowerSeries.coeff_mk ..
          rw [hcoef,abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (hK' F hn p.1 ha) (hB' _ hr _ hb) (abs_nonneg _) (mul_nonneg (by linarith) hv)
        _ ≤ C * V := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
          dsimp [C]
          have hJN : (j:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ hJ)
          nlinarith [mul_le_mul_of_nonneg_right hJN (show 0 ≤ K*V*B by positivity)]
    · rw [coeff_eq_zero_of_natDegree_lt (show (ordinaryNumerator A F).natDegree < j by
        have H := ordinaryNumerator_degree A (F:Set E)
        have hp : 0 < exposedFaceRank (F:Set E) := by simp [exposedFaceRank,hn]
        omega),abs_zero]
      exact mul_nonneg (by linarith) (actualFaceVolume_nonneg A hS hA F)
  · have hV : actualFaceVolume A hS hA F = 1 := by simp [actualFaceVolume,hn]
    rw [ordinaryNumerator,ite_eq_right hn,hV,mul_one,coeff_one]
    split <;> simp [hC,hC.trans' zero_le_one]

#print axioms ordinaryNumerator_uniform_bound
end KiwiLean.Wave1_1
