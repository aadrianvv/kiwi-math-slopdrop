module

public import KiwiLean.S0256.Elsner

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology Matrix.Norms.L2Operator

noncomputable section

theorem abs_isRealEigenvalue_le_of_nonneg_of_pos_eigenvector
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    {r : ℝ} (hAv : A.mulVec v = r • v) (q : ι → Fin 2) {mu : ℝ}
    (hmu : IsRealEigenvalue (signedMatrix A q) mu) :
    |mu| ≤ r := by
  obtain ⟨x, hx, hAx⟩ := hmu
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i => h i)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => |x i| / v i) Finset.univ_nonempty
  let m := |x k| / v k
  have hm : 0 < m := by
    exact (div_pos (abs_pos.mpr hi₀) (hv i₀)).trans_le (hk i₀ (Finset.mem_univ i₀))
  have hmax (j : ι) : |x j| ≤ m * v j := by
    have h := mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ j)) (hv j).le
    rw [div_mul_cancel₀ _ (ne_of_gt (hv j))] at h
    simpa [m] using h
  have hmv : m * v k = |x k| := by
    exact div_mul_cancel₀ _ (ne_of_gt (hv k))
  have hxk : 0 < |x k| := by
    rw [← hmv]
    exact mul_pos hm (hv k)
  have hsabs (i : ι) : |signValue (q i)| = 1 := by
    have hq : q i = 0 ∨ q i = 1 := by omega
    rcases hq with hq | hq <;> simp [signValue, hq]
  have hexpand : (signedMatrix A q).mulVec x k =
      ∑ j, signValue (q k) * A k j * x j := by
    simp [signedMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
  have hexpandv : A.mulVec v k = ∑ j, A k j * v j := by
    rfl
  have htriangle : |mu| * |x k| ≤ ∑ j, A k j * |x j| := by
    calc
      |mu| * |x k| = |mu * x k| := (abs_mul _ _).symm
      _ = |(signedMatrix A q).mulVec x k| := by rw [hAx]; rfl
      _ = |∑ j, signValue (q k) * A k j * x j| := by rw [hexpand]
      _ ≤ ∑ j, |signValue (q k) * A k j * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, A k j * |x j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_mul, hsabs, abs_of_nonneg (hA k j)]
        ring
  have hsum : (∑ j, A k j * |x j|) ≤ r * |x k| := by
    calc
      _ ≤ ∑ j, A k j * (m * v j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hA k j)
      _ = m * ∑ j, A k j * v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = m * A.mulVec v k := by rw [hexpandv]
      _ = m * (r * v k) := by rw [hAv]; rfl
      _ = r * |x k| := by rw [← hmv]; ring
  exact le_of_mul_le_mul_right (htriangle.trans hsum) hxk

theorem signRealRadius_le_of_nonneg_of_pos_eigenvector
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    {r : ℝ} (hAv : A.mulVec v = r • v) :
    signRealRadius A ≤ r := by
  have hr : 0 ≤ r := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hi : A.mulVec v i = r * v i := by simpa using congrFun hAv i
    have hnonneg : 0 ≤ r * v i := by
      rw [← hi]
      rw [show A.mulVec v i = ∑ j, A i j * v j from rfl]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hv j).le
    exact le_of_mul_le_mul_right (by simpa using hnonneg) (hv i)
  apply csSup_le (signRealRadiusSet_nonempty A)
  intro a ha
  rcases ha with rfl | ⟨q, mu, hmu, rfl⟩
  · exact hr
  · exact abs_isRealEigenvalue_le_of_nonneg_of_pos_eigenvector A hA v hv hAv q hmu

theorem signedMatrix_unsigned {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : signedMatrix A (fun _ => 0) = A := by
  ext i j
  simp [signedMatrix, signValue]

theorem le_signRealRadius_of_isRealEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : IsRealEigenvalue A r) : r ≤ signRealRadius A := by
  have h' : IsRealEigenvalue (signedMatrix A (fun _ => 0)) r := by
    simpa only [signedMatrix_unsigned] using h
  simpa only [abs_of_nonneg hr] using
    abs_isRealEigenvalue_le_signRealRadius A (fun _ => 0) h'

theorem signRealRadius_eq_of_nonneg_of_pos_eigenvector
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    {r : ℝ} (hr : 0 ≤ r) (hAr : IsRealEigenvalue A r) (hAv : A.mulVec v = r • v) :
    signRealRadius A = r := by
  apply le_antisymm
  · exact signRealRadius_le_of_nonneg_of_pos_eigenvector A hA v hv hAv
  · exact le_signRealRadius_of_isRealEigenvalue A hr hAr

end

end KiwiLean.S0256
