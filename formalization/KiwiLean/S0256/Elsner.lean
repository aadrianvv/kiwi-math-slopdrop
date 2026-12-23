module

public import KiwiLean.S0256.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology Matrix.Norms.L2Operator

noncomputable section

theorem elsner_power_bound_succ {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : signRealRadius A < signRealRadius B) :
    (signRealRadius B - signRealRadius A) ^ (n + 1) ≤
      (‖A‖ + ‖B‖) ^ n * ‖A - B‖ := by
  have hBpos : 0 < signRealRadius B := (signRealRadius_nonneg A).trans_lt h
  obtain ⟨q, hq⟩ := exists_signed_eigenvalue_eq_signRealRadius B hBpos
  obtain ⟨x, hx, hBx⟩ := exists_unit_euclidean_eigenvector B q hq
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_zero_eq x hx
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    signRealRadius B • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - signedMatrix A q
  have hdet : (signRealRadius B - signRealRadius A) ^ (n + 1) ≤ M.det := by
    simpa only [M, signedMatrix, Fintype.card_fin] using
      det_sub_diagonal_mul_lower_bound_signRealRadius A
      (fun i => signValue (q i)) (fun i => signValue_eq_one_or_neg_one (q i)) h
  have hdet0 : 0 ≤ M.det :=
    (pow_nonneg (sub_nonneg.mpr h.le) (n + 1)).trans hdet
  have hhad := abs_det_le_prod_norm_image_orthonormalBasis b M
  rw [abs_of_nonneg hdet0, Fin.prod_univ_succ, hb] at hhad
  have hMnorm : ‖M‖ ≤ signRealRadius B + ‖A‖ := by
    calc
      ‖M‖ ≤ ‖signRealRadius B • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)‖ +
          ‖signedMatrix A q‖ := norm_sub_le _ _
      _ = signRealRadius B + ‖signedMatrix A q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hBpos, norm_one, mul_one]
      _ ≤ signRealRadius B + ‖A‖ := add_le_add (le_refl _) (norm_signedMatrix_le A q)
  have hMnorm' : ‖M‖ ≤ ‖A‖ + ‖B‖ := by
    calc
      ‖M‖ ≤ signRealRadius B + ‖A‖ := hMnorm
      _ ≤ ‖B‖ + ‖A‖ := add_le_add (signRealRadius_le_norm B) (le_refl _)
      _ = ‖A‖ + ‖B‖ := add_comm _ _
  have hcol (j : Fin (n + 1)) :
      ‖Matrix.toEuclideanLin M (b j)‖ ≤ ‖A‖ + ‖B‖ := by
    change ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) M (b j)‖ ≤ _
    calc
      _ ≤ ‖M‖ * ‖b j‖ := (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) M).le_opNorm _
      _ = ‖M‖ := by rw [b.orthonormal.norm_eq_one j, mul_one]
      _ ≤ _ := hMnorm'
  have heq : Matrix.toEuclideanLin M x =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) (signedMatrix (B - A) q) x := by
    change Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) M x = _
    simp [M, signedMatrix_sub, hBx]
  have hfirst : ‖Matrix.toEuclideanLin M x‖ ≤ ‖A - B‖ := by
    rw [heq]
    calc
      _ ≤ ‖signedMatrix (B - A) q‖ * ‖x‖ :=
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ)
          (signedMatrix (B - A) q)).le_opNorm _
      _ = ‖signedMatrix (B - A) q‖ := by rw [hx, mul_one]
      _ ≤ ‖B - A‖ := norm_signedMatrix_le _ _
      _ = ‖A - B‖ := norm_sub_rev _ _
  have htail : (∏ i : Fin n, ‖Matrix.toEuclideanLin M (b i.succ)‖) ≤
      (‖A‖ + ‖B‖) ^ n := by
    calc
      _ ≤ ∏ _i : Fin n, (‖A‖ + ‖B‖) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hcol i.succ)
      _ = _ := by simp
  refine hdet.trans (hhad.trans ?_)
  simpa [mul_comm] using
    mul_le_mul hfirst htail (Finset.prod_nonneg fun i _ => norm_nonneg _) (norm_nonneg _)

theorem rpow_holder_of_pow_bound {x C D : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : x ^ (n + 1) ≤ C ^ n * D) :
    x ≤ C ^ (1 - 1 / (n + 1 : ℝ)) * D ^ (1 / (n + 1 : ℝ)) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg hx (n + 1)) h (inv_pos.mpr hN).le
  have hleft : (x ^ (n + 1)) ^ ((n + 1 : ℝ))⁻¹ = x := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Real.pow_rpow_inv_natCast (n := n + 1) hx (by omega))
  rw [hleft] at hroot
  have hCpow : (C ^ n) ^ ((n + 1 : ℝ))⁻¹ = C ^ (1 - 1 / (n + 1 : ℝ)) := by
    rw [← Real.rpow_natCast_mul hC]
    congr 1
    field_simp
    ring
  rw [Real.mul_rpow (pow_nonneg hC n) hD, hCpow] at hroot
  simpa only [one_div] using hroot

theorem elsner_ordered_radius_bound_succ {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : signRealRadius A ≤ signRealRadius B) :
    signRealRadius B - signRealRadius A ≤
      (‖A‖ + ‖B‖) ^ (1 - 1 / (n + 1 : ℝ)) * ‖A - B‖ ^ (1 / (n + 1 : ℝ)) := by
  by_cases heq : signRealRadius A = signRealRadius B
  · rw [heq]
    simp only [sub_self]
    positivity
  · have hlt : signRealRadius A < signRealRadius B := lt_of_le_of_ne h heq
    exact rpow_holder_of_pow_bound (sub_nonneg.mpr h)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      (elsner_power_bound_succ A B hlt)

theorem elsner_abs_radius_bound_succ {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    |signRealRadius A - signRealRadius B| ≤
      (‖A‖ + ‖B‖) ^ (1 - 1 / (n + 1 : ℝ)) * ‖A - B‖ ^ (1 / (n + 1 : ℝ)) := by
  rcases le_total (signRealRadius A) (signRealRadius B) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using elsner_ordered_radius_bound_succ A B h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [add_comm ‖B‖ ‖A‖, norm_sub_rev B A] using
      elsner_ordered_radius_bound_succ B A h

theorem elsner_bounded_set_bound_succ {n : ℕ} {R : ℝ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    |signRealRadius A - signRealRadius B| ≤
      (2 * R) ^ (1 - 1 / (n + 1 : ℝ)) * ‖A - B‖ ^ (1 / (n + 1 : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg A).trans hA
  have hfrac : 1 / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < n + 1)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hC : ‖A‖ + ‖B‖ ≤ 2 * R := by
    calc
      _ ≤ R + R := add_le_add hA hB
      _ = 2 * R := by ring
  have hpow := Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hC
    (sub_nonneg.mpr hfrac)
  exact (elsner_abs_radius_bound_succ A B).trans
    (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _))

end

end KiwiLean.S0256
