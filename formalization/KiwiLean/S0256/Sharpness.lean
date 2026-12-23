module

public import KiwiLean.S0256.Perron
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology Matrix.Norms.L2Operator

noncomputable section

def superShift (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  if i.val + 1 = j.val then 1 else 0

def cornerEntry (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  if i.val = n ∧ j.val = 0 then 1 else 0

def elsnerFamily (n : ℕ) (ε : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 + Matrix.of (superShift n) + ε • Matrix.of (cornerEntry n)

def perronVector (n : ℕ) (t : ℝ) (i : Fin (n + 1)) : ℝ :=
  t ^ i.val

lemma elsnerFamily_apply (n : ℕ) (ε : ℝ) (i j : Fin (n + 1)) :
    elsnerFamily n ε i j = (if i = j then 1 else 0) +
      (if i.val + 1 = j.val then 1 else 0) +
        ε * (if i.val = n ∧ j.val = 0 then 1 else 0) := by
  simp [elsnerFamily, superShift, cornerEntry, Matrix.one_apply, mul_ite]

lemma elsnerFamily_nonneg {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (i j : Fin (n + 1)) :
    0 ≤ elsnerFamily n ε i j := by
  rw [elsnerFamily_apply]
  split <;> split <;> split <;> positivity

lemma elsnerFamily_mulVec (n : ℕ) (ε t : ℝ) (ht : t ^ (n + 1) = ε)
    (i : Fin (n + 1)) :
    (elsnerFamily n ε).mulVec (perronVector n t) i =
      (1 + t) * perronVector n t i := by
  simp only [Matrix.mulVec, dotProduct, elsnerFamily_apply, add_mul,
    Finset.sum_add_distrib]
  by_cases hi : i.val = n
  · have hshift : (∑ x : Fin (n + 1),
        (if i.val + 1 = x.val then 1 else 0) * perronVector n t x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : i.val + 1 ≠ x.val := by
        have hx := x.is_le
        omega
      simp [hne]
    have hcorner : (∑ x : Fin (n + 1),
        (ε * if i.val = n ∧ x.val = 0 then 1 else 0) * perronVector n t x) = ε := by
      calc
        _ = (ε * if i.val = n ∧ (0 : Fin (n + 1)).val = 0 then 1 else 0) *
            perronVector n t 0 := by
          apply Finset.sum_eq_single 0
          · intro b _ hb
            have hb0 : b.val ≠ 0 := by
              intro h
              apply hb
              apply Fin.ext
              exact h
            simp [hb0]
          · intro h
            exact (h (Finset.mem_univ 0)).elim
        _ = ε := by simp [hi, perronVector]
    have hpow : t * perronVector n t i = ε := by
      rw [perronVector, hi, ← pow_succ']
      exact ht
    rw [hshift, hcorner, hpow]
    have hdiag : (∑ x : Fin (n + 1),
        (if i = x then 1 else 0) * perronVector n t x) = perronVector n t i := by
      simp
    rw [hdiag]
    ring
  · have hi_lt : i.val < n := by
      have := i.is_le
      omega
    let next : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hshift : (∑ x : Fin (n + 1),
        (if i.val + 1 = x.val then 1 else 0) * perronVector n t x) =
        t * perronVector n t i := by
      calc
        _ = (if i.val + 1 = next.val then 1 else 0) * perronVector n t next := by
          apply Finset.sum_eq_single next
          · intro b _ hb
            have hne : i.val + 1 ≠ b.val := by
              intro h
              apply hb
              apply Fin.ext
              simpa [next] using h.symm
            simp [hne]
          · intro h
            exact (h (Finset.mem_univ next)).elim
        _ = t ^ (i.val + 1) := by simp [next, perronVector]
        _ = t * perronVector n t i := by
          rw [perronVector, pow_succ]
          ring
    have hcorner : (∑ x : Fin (n + 1),
        (ε * if i.val = n ∧ x.val = 0 then 1 else 0) * perronVector n t x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [hi]
    rw [hshift, hcorner]
    simp

def familyT (n : ℕ) (ε : ℝ) : ℝ :=
  ε ^ (1 / (n + 1 : ℝ))

lemma familyT_pow {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    familyT n ε ^ (n + 1) = ε := by
  simpa [familyT, one_div] using
    (Real.rpow_inv_natCast_pow (n := n + 1) hε (by omega))

lemma familyT_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < familyT n ε := by
  exact Real.rpow_pos_of_pos hε _

lemma perronVector_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin (n + 1)) :
    0 < perronVector n t i := by
  exact pow_pos ht _

lemma perronVector_ne_zero (n : ℕ) (t : ℝ) : perronVector n t ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [perronVector] at h0

lemma elsnerFamily_mulVec_familyT {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (elsnerFamily n ε).mulVec (perronVector n (familyT n ε)) =
      (1 + familyT n ε) • perronVector n (familyT n ε) := by
  funext i
  simpa using elsnerFamily_mulVec n ε (familyT n ε) (familyT_pow hε) i

lemma isRealEigenvalue_elsnerFamily {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    IsRealEigenvalue (elsnerFamily n ε) (1 + familyT n ε) := by
  refine ⟨perronVector n (familyT n ε), perronVector_ne_zero n _, ?_⟩
  exact elsnerFamily_mulVec_familyT hε

lemma signRealRadius_elsnerFamily {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    signRealRadius (elsnerFamily n ε) = 1 + familyT n ε := by
  have ht : 0 < familyT n ε := familyT_pos hε
  apply signRealRadius_eq_of_nonneg_of_pos_eigenvector
    (elsnerFamily n ε) (elsnerFamily_nonneg hε.le)
    (perronVector n (familyT n ε)) (perronVector_pos ht)
  · positivity
  · exact isRealEigenvalue_elsnerFamily hε.le
  · exact elsnerFamily_mulVec_familyT hε.le

lemma signedBase_apply (n : ℕ) (q : Fin (n + 1) → Fin 2) (i j : Fin (n + 1)) :
    signedMatrix (elsnerFamily n 0) q i j = signValue (q i) *
      ((if i = j then 1 else 0) + (if i.val + 1 = j.val then 1 else 0)) := by
  simp [signedMatrix, Matrix.diagonal_mul, elsnerFamily_apply]

lemma signedBase_diag (n : ℕ) (q : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) :
    signedMatrix (elsnerFamily n 0) q i i = signValue (q i) := by
  simp [signedBase_apply]

lemma signedBase_upperTriangular (n : ℕ) (q : Fin (n + 1) → Fin 2) :
    (signedMatrix (elsnerFamily n 0) q).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  have hval : j.val < i.val := hji
  have hij : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl i hji)
  have hshift : i.val + 1 ≠ j.val := by omega
  simp [signedBase_apply, hij, hshift]

lemma signedBase_charpoly (n : ℕ) (q : Fin (n + 1) → Fin 2) :
    (signedMatrix (elsnerFamily n 0) q).charpoly =
      ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (signValue (q i))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (signedBase_upperTriangular n q)]
  apply Finset.prod_congr rfl
  intro i _
  rw [signedBase_diag]

lemma abs_isRealEigenvalue_signedBase_le_one {n : ℕ} {q : Fin (n + 1) → Fin 2}
    {μ : ℝ} (hμ : IsRealEigenvalue (signedMatrix (elsnerFamily n 0) q) μ) :
    |μ| ≤ 1 := by
  rw [isRealEigenvalue_iff_isRoot_charpoly, signedBase_charpoly,
    Polynomial.isRoot_prod] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  have hi' : μ - signValue (q i) = 0 := by
    simpa [Polynomial.IsRoot.def] using hi
  have hmu : μ = signValue (q i) := sub_eq_zero.mp hi'
  rw [hmu]
  rcases signValue_eq_one_or_neg_one (q i) with h | h <;> rw [h] <;> norm_num

lemma base_charpoly (n : ℕ) :
    (elsnerFamily n 0).charpoly =
      ∏ _i : Fin (n + 1), (Polynomial.X - Polynomial.C (1 : ℝ)) := by
  have h := signedBase_charpoly n (fun _ => 0)
  rw [signedMatrix_unsigned] at h
  simpa [signValue] using h

lemma isRealEigenvalue_base_one (n : ℕ) :
    IsRealEigenvalue (elsnerFamily n 0) 1 := by
  rw [isRealEigenvalue_iff_isRoot_charpoly, base_charpoly, Polynomial.isRoot_prod]
  refine ⟨0, Finset.mem_univ _, ?_⟩
  simp [Polynomial.IsRoot.def]

lemma signRealRadius_base (n : ℕ) : signRealRadius (elsnerFamily n 0) = 1 := by
  apply le_antisymm
  · apply csSup_le (signRealRadiusSet_nonempty _)
    intro a ha
    rcases ha with rfl | ⟨q, μ, hμ, rfl⟩
    · norm_num
    · exact abs_isRealEigenvalue_signedBase_le_one hμ
  · exact le_signRealRadius_of_isRealEigenvalue (elsnerFamily n 0) zero_le_one
      (isRealEigenvalue_base_one n)

def cornerMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (cornerEntry n)

lemma cornerMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    cornerMatrix n i j = if i.val = n ∧ j.val = 0 then 1 else 0 := rfl

lemma corner_sum_last (n : ℕ) :
    (∑ x : Fin (n + 1), if x.val = n then
      if x.val = n then (1 : ℝ) else 0 else 0) = 1 := by
  calc
    _ = ∑ x : Fin (n + 1), if x.val = n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x.val = n <;> simp [h]
    _ = (if (Fin.last n).val = n then (1 : ℝ) else 0) := by
      apply Finset.sum_eq_single (Fin.last n)
      · intro b _ hb
        have hbne : b.val ≠ n := by
          intro h
          apply hb
          apply Fin.ext
          simpa using h
        simp [hbne]
      · intro h
        exact (h (Finset.mem_univ (Fin.last n))).elim
    _ = 1 := by simp

lemma cornerMatrix_conjTranspose_mul_self (n : ℕ) :
    Matrix.conjTranspose (cornerMatrix n) * cornerMatrix n =
      Matrix.diagonal (fun j : Fin (n + 1) => if j = 0 then 1 else 0) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simpa [Matrix.mul_apply, cornerMatrix_apply] using
        corner_sum_last n
    · have hj' : ¬(0 : Fin (n + 1)) = j := Ne.symm hj
      simp [Matrix.mul_apply, cornerMatrix_apply, hj, hj']
  · by_cases hj : j = 0
    · subst j
      simp [Matrix.mul_apply, cornerMatrix_apply, hi]
    · simp [Matrix.mul_apply, cornerMatrix_apply, Matrix.diagonal_apply, hi, hj]

lemma cornerProjection_norm (n : ℕ) :
    ‖Matrix.diagonal (fun j : Fin (n + 1) => if j = 0 then (1 : ℝ) else 0)‖ = 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases h : i = 0 <;> simp [h]
  · have h := norm_le_pi_norm
      (fun j : Fin (n + 1) => if j = 0 then (1 : ℝ) else 0) 0
    simpa using h

lemma cornerMatrix_norm (n : ℕ) : ‖cornerMatrix n‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (cornerMatrix n)
  rw [cornerMatrix_conjTranspose_mul_self, cornerProjection_norm] at h
  have hn := norm_nonneg (cornerMatrix n)
  nlinarith

lemma elsnerFamily_sub_zero (n : ℕ) (ε : ℝ) :
    elsnerFamily n ε - elsnerFamily n 0 = ε • cornerMatrix n := by
  ext i j
  simp [elsnerFamily, cornerMatrix, cornerEntry]

lemma norm_elsnerFamily_sub_zero (n : ℕ) (ε : ℝ) :
    ‖elsnerFamily n ε - elsnerFamily n 0‖ = |ε| := by
  rw [elsnerFamily_sub_zero, norm_smul, cornerMatrix_norm, mul_one, Real.norm_eq_abs]

lemma norm_elsnerFamily_sub_zero_of_nonneg {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ‖elsnerFamily n ε - elsnerFamily n 0‖ = ε := by
  rw [norm_elsnerFamily_sub_zero, abs_of_nonneg hε]

def superShiftMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (superShift n)

lemma superShiftMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    superShiftMatrix n i j = if i.val + 1 = j.val then 1 else 0 := rfl

lemma superShift_sum_eq_zero (n : ℕ) :
    (∑ x : Fin (n + 1), if x.val + 1 = (0 : Fin (n + 1)).val then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp

lemma superShift_sum_eq_one {n : ℕ} {k : Fin (n + 1)} (hk : 0 < k.val) :
    (∑ x : Fin (n + 1), if x.val + 1 = k.val then (1 : ℝ) else 0) = 1 := by
  let pred : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  calc
    _ = (if pred.val + 1 = k.val then (1 : ℝ) else 0) := by
      apply Finset.sum_eq_single pred
      · intro b _ hb
        have hbne : b.val + 1 ≠ k.val := by
          intro h
          apply hb
          apply Fin.ext
          have hpred : pred.val = k.val - 1 := rfl
          omega
        simp [hbne]
      · intro h
        exact (h (Finset.mem_univ pred)).elim
    _ = 1 := by
      have hpred : pred.val + 1 = k.val := by
        dsimp [pred]
        omega
      simp [hpred]

lemma superShiftMatrix_conjTranspose_mul_self (n : ℕ) :
    Matrix.conjTranspose (superShiftMatrix n) * superShiftMatrix n =
      Matrix.diagonal (fun j : Fin (n + 1) => if j.val = 0 then 0 else 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, superShiftMatrix_apply,
    Matrix.diagonal_apply, star_trivial]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := by
        apply Fin.ext
        simpa using hi
      subst i
      have hsum : (∑ x : Fin (n + 1),
          (if x.val + 1 = (0 : Fin (n + 1)).val then (1 : ℝ) else 0) *
            (if x.val + 1 = (0 : Fin (n + 1)).val then 1 else 0)) = 0 := by
        calc
          _ = ∑ x : Fin (n + 1), if x.val + 1 = (0 : Fin (n + 1)).val then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : x.val + 1 = (0 : Fin (n + 1)).val <;> simp [h]
          _ = 0 := superShift_sum_eq_zero n
      rw [hsum]
      simp
    · have hipos : 0 < i.val := by omega
      have hsum : (∑ x : Fin (n + 1),
          (if x.val + 1 = i.val then (1 : ℝ) else 0) *
            (if x.val + 1 = i.val then 1 else 0)) = 1 := by
        calc
          _ = ∑ x : Fin (n + 1), if x.val + 1 = i.val then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : x.val + 1 = i.val <;> simp [h]
          _ = 1 := superShift_sum_eq_one hipos
      rw [hsum]
      simp [hi]
  · have hsum : (∑ x : Fin (n + 1),
        (if x.val + 1 = i.val then (1 : ℝ) else 0) *
          (if x.val + 1 = j.val then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hi : x.val + 1 = i.val
      · by_cases hj : x.val + 1 = j.val
        · have hval : i.val = j.val := by omega
          exact (hij (Fin.ext hval)).elim
        · rw [ite_eq_left hi, ite_eq_right hj, mul_zero]
      · rw [ite_eq_right hi, zero_mul]
    rw [hsum]
    simp [hij]

lemma superShiftProjection_norm_le (n : ℕ) :
    ‖Matrix.diagonal (fun j : Fin (n + 1) => if j.val = 0 then (0 : ℝ) else 1)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases hi : i.val = 0 <;> simp [hi]

lemma superShiftMatrix_norm_le (n : ℕ) : ‖superShiftMatrix n‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (superShiftMatrix n)
  rw [superShiftMatrix_conjTranspose_mul_self] at h
  have hp := superShiftProjection_norm_le n
  have hn := norm_nonneg (superShiftMatrix n)
  nlinarith

lemma elsnerFamily_norm_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ‖elsnerFamily n ε‖ ≤ 2 + ε := by
  have hc : ‖ε • cornerMatrix n‖ = ε := by
    rw [norm_smul, cornerMatrix_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hε]
  calc
    ‖elsnerFamily n ε‖ ≤ ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
        superShiftMatrix n‖ + ‖ε • cornerMatrix n‖ := by
      exact norm_add_le _ _
    _ ≤ (‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)‖ +
        ‖superShiftMatrix n‖) + ‖ε • cornerMatrix n‖ := by
      exact add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ (1 + 1) + ε := by
      rw [norm_one, hc]
      exact add_le_add (add_le_add (le_refl _) (superShiftMatrix_norm_le n)) (le_refl _)
    _ = 2 + ε := by ring

lemma elsnerFamily_radius_gap {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    |signRealRadius (elsnerFamily n ε) - signRealRadius (elsnerFamily n 0)| =
      familyT n ε := by
  rw [signRealRadius_elsnerFamily hε, signRealRadius_base]
  have ht : 0 < familyT n ε := familyT_pos hε
  rw [show 1 + familyT n ε - 1 = familyT n ε by ring, abs_of_pos ht]

lemma exists_familyT_counterexample {n : ℕ} {α K : ℝ}
    (hα : 1 / (n + 1 : ℝ) < α) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ K * ε ^ α < familyT n ε := by
  let β : ℝ := α - 1 / (n + 1 : ℝ)
  let a : ℝ := 1 / (K + 1)
  let ε : ℝ := a ^ β⁻¹
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hβ : 0 < β := by
    dsimp [β]
    linarith
  have hKa : 0 < K + 1 := by linarith
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos zero_lt_one hKa
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact (div_le_one hKa).mpr (by linarith)
  have hε : 0 < ε := Real.rpow_pos_of_pos ha _
  have hε1 : ε ≤ 1 := Real.rpow_le_one ha.le ha1 (inv_nonneg.mpr hβ.le)
  have hεβ : ε ^ β = a := by
    dsimp [ε]
    exact Real.rpow_inv_rpow ha.le hβ.ne'
  have hpow : ε ^ α = ε ^ (1 / (n + 1 : ℝ)) * ε ^ β := by
    rw [← Real.rpow_add hε]
    congr 1
    dsimp [β]
    ring
  have hKβ : K * ε ^ β < 1 := by
    rw [hεβ]
    have hfrac : K * a = K / (K + 1) := by
      dsimp [a]
      ring
    rw [hfrac, div_lt_one hKa]
    linarith
  have hεu : 0 < ε ^ (1 / (n + 1 : ℝ)) := Real.rpow_pos_of_pos hε _
  refine ⟨ε, hε, hε1, ?_⟩
  rw [hpow]
  change K * (ε ^ (1 / (n + 1 : ℝ)) * ε ^ β) < ε ^ (1 / (n + 1 : ℝ))
  calc
    K * (ε ^ (1 / (n + 1 : ℝ)) * ε ^ β) =
        ε ^ (1 / (n + 1 : ℝ)) * (K * ε ^ β) := by ring
    _ < ε ^ (1 / (n + 1 : ℝ)) * 1 := mul_lt_mul_of_pos_left hKβ hεu
    _ = ε ^ (1 / (n + 1 : ℝ)) := mul_one _

lemma elsnerFamily_no_uniform_improved_exponent {n : ℕ} {α K : ℝ}
    (hα : 1 / (n + 1 : ℝ) < α) (hK : 0 ≤ K) :
    ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |signRealRadius (elsnerFamily n ε) - signRealRadius (elsnerFamily n 0)| ≤
        K * ‖elsnerFamily n ε - elsnerFamily n 0‖ ^ α := by
  intro h
  obtain ⟨ε, hε, hε1, hcounter⟩ := exists_familyT_counterexample hα hK
  have hbound := h ε hε hε1
  rw [elsnerFamily_radius_gap hε, norm_elsnerFamily_sub_zero_of_nonneg hε.le] at hbound
  exact (not_lt_of_ge hbound) hcounter

lemma rpow_le_five_abs {S β : ℝ} (hS1 : 1 ≤ S) (hS5 : S ≤ 5) :
    S ^ β ≤ (5 : ℝ) ^ |β| := by
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]
    exact Real.rpow_le_rpow (by linarith) hS5 hβ
  · have hβ0 : β ≤ 0 := le_of_not_ge hβ
    rw [abs_of_neg (lt_of_not_ge hβ)]
    calc
      S ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 hβ0
      _ ≤ (5 : ℝ) ^ (-β) := Real.one_le_rpow (by norm_num) (neg_nonneg.mpr hβ0)

lemma elsnerFamily_norm_sum_bounds {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ ‖elsnerFamily n ε‖ + ‖elsnerFamily n 0‖ ∧
      ‖elsnerFamily n ε‖ + ‖elsnerFamily n 0‖ ≤ 5 := by
  have hb : 1 ≤ ‖elsnerFamily n 0‖ := by
    rw [← signRealRadius_base n]
    exact signRealRadius_le_norm _
  have hbase : ‖elsnerFamily n 0‖ ≤ 2 := by
    simpa using (elsnerFamily_norm_le (n := n) (ε := 0) (by norm_num))
  have hfamily : ‖elsnerFamily n ε‖ ≤ 2 + ε := elsnerFamily_norm_le hε.le
  have hf0 : 0 ≤ ‖elsnerFamily n ε‖ := norm_nonneg _
  constructor <;> linarith

lemma elsnerFamily_no_improved_norm_factor {n : ℕ} {α : ℝ}
    (hα : 1 / (n + 1 : ℝ) < α) :
    ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |signRealRadius (elsnerFamily n ε) - signRealRadius (elsnerFamily n 0)| ≤
        (‖elsnerFamily n ε‖ + ‖elsnerFamily n 0‖) ^ (1 - α) *
          ‖elsnerFamily n ε - elsnerFamily n 0‖ ^ α := by
  intro h
  apply elsnerFamily_no_uniform_improved_exponent (n := n) (α := α)
    (K := (5 : ℝ) ^ |1 - α|) hα (Real.rpow_nonneg (by norm_num) _)
  intro ε hε hε1
  have hbound := h ε hε hε1
  have hnorm := elsnerFamily_norm_sum_bounds (n := n) hε hε1
  have hfactor : (‖elsnerFamily n ε‖ + ‖elsnerFamily n 0‖) ^ (1 - α) ≤
      (5 : ℝ) ^ |1 - α| := rpow_le_five_abs hnorm.1 hnorm.2
  have hpow0 : 0 ≤ ‖elsnerFamily n ε - elsnerFamily n 0‖ ^ α :=
    Real.rpow_nonneg (norm_nonneg _) _
  exact hbound.trans (mul_le_mul_of_nonneg_right hfactor hpow0)

theorem elsner_exponent_optimal {n : ℕ} {α : ℝ}
    (hα : 1 / (n + 1 : ℝ) < α) :
    ¬ ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      |signRealRadius A - signRealRadius B| ≤
        (‖A‖ + ‖B‖) ^ (1 - α) * ‖A - B‖ ^ α := by
  intro h
  apply elsnerFamily_no_improved_norm_factor (n := n) hα
  intro ε hε hε1
  exact h (elsnerFamily n ε) (elsnerFamily n 0)

theorem s0256_ranked_closure :
    (∀ (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      |signRealRadius A - signRealRadius B| ≤
        (‖A‖ + ‖B‖) ^ (1 - 1 / (n + 1 : ℝ)) * ‖A - B‖ ^ (1 / (n + 1 : ℝ))) ∧
    (∀ (n : ℕ) (α : ℝ), 1 / (n + 1 : ℝ) < α →
      ¬ ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        |signRealRadius A - signRealRadius B| ≤
          (‖A‖ + ‖B‖) ^ (1 - α) * ‖A - B‖ ^ α) := by
  constructor
  · intro n A B
    exact elsner_abs_radius_bound_succ A B
  · intro n α hα
    exact elsner_exponent_optimal hα

end

end KiwiLean.S0256
