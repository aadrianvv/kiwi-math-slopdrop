import KiwiLean.S0141.Basic

/-!
# S0141: the normalized-edge volume identity

Replacing each cyclic edge `e i` by `u i = e i / ℓ i`, with `ℓ i = N (e i)`, changes the
simplex volume by the factor `(∑ i, ℓ i) / ∏ i, ℓ i`: the difference matrix of the `u`'s
is a rank-one update of a diagonal rescaling of the difference matrix of the `e`'s.
The standard difference formula for the volume agrees with the determinant of the cyclic
edge matrix.
-/

namespace KiwiLean.S0141

open Finset Matrix

noncomputable section

variable {d : ℕ}

lemma det_one_add_row (c : ℝ) (w : Fin d → ℝ) :
    (1 + Matrix.of (fun (_ : Fin d) (j : Fin d) => c * w j)).det = 1 + c * ∑ j, w j := by
  have key := Matrix.det_one_add_mul_comm
    (A := Matrix.of (fun (_ : Fin d) (_ : Fin 1) => c))
    (B := Matrix.of (fun (_ : Fin 1) (j : Fin d) => w j))
  have h1 : (Matrix.of (fun (_ : Fin d) (_ : Fin 1) => c) : Matrix (Fin d) (Fin 1) ℝ) *
      Matrix.of (fun (_ : Fin 1) (j : Fin d) => w j)
      = Matrix.of (fun (_ : Fin d) (j : Fin d) => c * w j) := by
    ext i j
    simp [Matrix.mul_apply]
  have h2 : (Matrix.of (fun (_ : Fin 1) (j : Fin d) => w j) : Matrix (Fin 1) (Fin d) ℝ) *
      Matrix.of (fun (_ : Fin d) (_ : Fin 1) => c)
      = Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => ∑ j, w j * c) := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [h1, h2] at key
  rw [key, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
  have hsum : (∑ j, w j * c) = c * ∑ j, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum]
/-- **Key identity.** Replacing every cyclic edge by its normalisation divides the
volume by the product of the edge lengths and multiplies it by their sum. -/
theorem simplexVolume_normalized (e : Fin (d+1) → Pt d) (he : ∑ i, e i = 0)
    (ℓ : Fin (d+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    simplexVolume (fun i => (ℓ i)⁻¹ • e i) = edgeVolume e * ((∑ i, ℓ i) / ∏ i, ℓ i) := by
  classical
  set u : Fin (d+1) → Pt d := fun i => (ℓ i)⁻¹ • e i with hu
  have hrel : ∑ i, ℓ i • u i = 0 := by
    have h : ∀ i, ℓ i • u i = e i := by
      intro i
      simp only [hu, smul_smul]
      rw [mul_inv_cancel₀ (ne_of_gt (hℓ i)), one_smul]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h i), he]
  have hsplit : (∑ j : Fin d, ℓ (Fin.succ j) • u (Fin.succ j)) + ℓ 0 • u 0 = 0 := by
    rw [← hrel, Fin.sum_univ_succ, add_comm]
  have hu0 : u 0 = (ℓ 0)⁻¹ • (ℓ 0 • u 0) := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hℓ 0)), one_smul]
  have hX : (ℓ 0)⁻¹ • (∑ j : Fin d, ℓ (Fin.succ j) • u (Fin.succ j)) = -u 0 := by
    rw [eq_neg_iff_add_eq_zero, hu0, ← smul_add, hsplit, smul_zero]
  have hp : (∑ j : Fin d, ((ℓ 0)⁻¹ * ℓ (Fin.succ j)) • u (Fin.succ j)) = -u 0 := by
    have h1 : (∑ j : Fin d, ((ℓ 0)⁻¹ * ℓ (Fin.succ j)) • u (Fin.succ j))
        = (ℓ 0)⁻¹ • ∑ j : Fin d, ℓ (Fin.succ j) • u (Fin.succ j) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun j _ => (smul_smul _ _ _).symm)
    rw [h1, hX]
  set T : Matrix (Fin d) (Fin d) ℝ :=
    1 + Matrix.of (fun (j : Fin d) (_ : Fin d) => (ℓ 0)⁻¹ * ℓ (Fin.succ j)) with hT
  have hTc : ∀ (j c : Fin d), T j c
      = (if j = c then (1 : ℝ) else 0) + (ℓ 0)⁻¹ * ℓ (Fin.succ j) := by
    intro j c
    simp [hT, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hmul : edgeMatrix u * T
      = Matrix.of (fun (r : Fin d) (c : Fin d) => u (Fin.succ c) r - u 0 r) := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hstep : (∑ j : Fin d, edgeMatrix u r j * T j c)
        = (∑ j : Fin d, edgeMatrix u r j * (if j = c then (1:ℝ) else 0))
          + ∑ j : Fin d, edgeMatrix u r j * ((ℓ 0)⁻¹ * ℓ (Fin.succ j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hTc j c]; ring)
    rw [hstep]
    have hfirst : (∑ j : Fin d, edgeMatrix u r j * (if j = c then (1:ℝ) else 0))
        = u (Fin.succ c) r := by
      rw [Finset.sum_eq_single c]
      · simp [edgeMatrix]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hsecond : (∑ j : Fin d, edgeMatrix u r j * ((ℓ 0)⁻¹ * ℓ (Fin.succ j)))
        = (-u 0) r := by
      have hpt := congrFun hp r
      rw [Finset.sum_apply] at hpt
      rw [← hpt]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [edgeMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfirst, hsecond]
    simp only [Pi.neg_apply, sub_eq_add_neg]
  have hdetA : (edgeMatrix u).det
      = (∏ c : Fin d, (ℓ (Fin.succ c))⁻¹) * (edgeMatrix e).det := by
    have hdiag : edgeMatrix u
        = edgeMatrix e * Matrix.diagonal (fun c : Fin d => (ℓ (Fin.succ c))⁻¹) := by
      ext r c
      simp [edgeMatrix, Matrix.mul_diagonal, hu, mul_comm]
    rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  have hdetT : T.det = 1 + (ℓ 0)⁻¹ * ∑ c : Fin d, ℓ (Fin.succ c) := by
    have htr : Tᵀ = 1 + Matrix.of (fun (_ : Fin d) (j : Fin d) => (ℓ 0)⁻¹ * ℓ (Fin.succ j)) := by
      ext j c
      simp [hT, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, eq_comm]
    rw [← Matrix.det_transpose, htr]
    simpa using det_one_add_row ((ℓ 0)⁻¹) (fun c => ℓ (Fin.succ c))
  have hsumsplit : (∑ i, ℓ i) = ℓ 0 + ∑ c : Fin d, ℓ (Fin.succ c) := Fin.sum_univ_succ ℓ
  have hprodsplit : (∏ i, ℓ i) = ℓ 0 * ∏ c : Fin d, ℓ (Fin.succ c) := Fin.prod_univ_succ ℓ
  have hPpos : 0 < ∏ c : Fin d, ℓ (Fin.succ c) :=
    Finset.prod_pos (fun c _ => hℓ (Fin.succ c))
  have hPinv : (∏ c : Fin d, (ℓ (Fin.succ c))⁻¹) = (∏ c : Fin d, ℓ (Fin.succ c))⁻¹ := by
    simp
  have hkey : (∑ i, ℓ i) / ∏ i, ℓ i
      = (∏ c : Fin d, (ℓ (Fin.succ c))⁻¹)
        * (1 + (ℓ 0)⁻¹ * ∑ c : Fin d, ℓ (Fin.succ c)) := by
    rw [hPinv, hsumsplit, hprodsplit]
    field_simp
    rw [add_div, div_self (ne_of_gt (hℓ 0))]
  have hkey' : (∏ c : Fin d, (ℓ (Fin.succ c))⁻¹)
      * (1 + (ℓ 0)⁻¹ * ∑ c : Fin d, ℓ (Fin.succ c)) = (∑ i, ℓ i) / ∏ i, ℓ i := hkey.symm
  have hAllpos : 0 < ∏ i : Fin (d+1), ℓ i := Finset.prod_pos (fun i _ => hℓ i)
  have hnonneg : (0:ℝ) ≤ (∑ i, ℓ i) / ∏ i, ℓ i :=
    div_nonneg (Finset.sum_nonneg (fun i _ => le_of_lt (hℓ i))) (le_of_lt hAllpos)
  have hdetSu : (Matrix.of (fun (r : Fin d) (c : Fin d) => u (Fin.succ c) r - u 0 r)).det
      = (edgeMatrix e).det * ((∑ i, ℓ i) / ∏ i, ℓ i) := by
    rw [← hmul, Matrix.det_mul, hdetA, hdetT]
    calc (∏ c : Fin d, (ℓ (Fin.succ c))⁻¹) * (edgeMatrix e).det
          * (1 + (ℓ 0)⁻¹ * ∑ c : Fin d, ℓ (Fin.succ c))
        = (edgeMatrix e).det * ((∏ c : Fin d, (ℓ (Fin.succ c))⁻¹)
            * (1 + (ℓ 0)⁻¹ * ∑ c : Fin d, ℓ (Fin.succ c))) := by ring
      _ = (edgeMatrix e).det * ((∑ i, ℓ i) / ∏ i, ℓ i) := by rw [hkey']
  have habs : |(Matrix.of (fun (r : Fin d) (c : Fin d) => u (Fin.succ c) r - u 0 r)).det|
      = |(edgeMatrix e).det| * ((∑ i, ℓ i) / ∏ i, ℓ i) := by
    rw [hdetSu, abs_mul, abs_of_nonneg hnonneg]
  rw [simplexVolume, edgeVolume, habs]
  ring
/-- The standard difference formula for the simplex volume agrees with the
determinant of the cyclic edge family. -/
theorem simplexVolume_eq_edgeVolume (v : Fin (d+1) → Pt d) :
    simplexVolume v = edgeVolume (edgeOf v) := by
  classical
  have hsum : ∑ i, edgeOf v i = 0 := sum_edgeOf v
  have he0 : edgeOf v 0 = -(∑ j : Fin d, edgeOf v (Fin.succ j)) := by
    have h := hsum
    rw [Fin.sum_univ_succ] at h
    rw [eq_neg_iff_add_eq_zero]
    exact h
  have hrot : ∀ c : Fin d, edgeOf v (Fin.castSucc c) = v (Fin.succ c) - v (Fin.castSucc c) := by
    intro c
    have h : finRotate (d+1) (Fin.castSucc c) = Fin.succ c := by
      have h2 := finRotate_of_lt (n := d) (k := (c:ℕ)) c.isLt
      have e1 : (Fin.castSucc c : Fin (d+1)) = ⟨(c:ℕ), c.isLt.trans (Nat.lt_succ_self d)⟩ := rfl
      have e2 : (Fin.succ c : Fin (d+1)) = ⟨(c:ℕ)+1, Nat.succ_lt_succ c.isLt⟩ := rfl
      rw [e1, e2]
      exact h2
    simp only [edgeOf, h]
  have hsplit : ∀ (n : ℕ) (hn : n < d),
      (∑ j : Fin d, (if n ≤ (j:ℕ) then edgeOf v (Fin.succ j) else 0))
        = edgeOf v (Fin.succ ⟨n, hn⟩)
          + ∑ j : Fin d, (if n+1 ≤ (j:ℕ) then edgeOf v (Fin.succ j) else 0) := by
    intro n hn
    have hset : (Finset.univ.filter (fun j : Fin d => n ≤ (j:ℕ)))
        = insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin d => n + 1 ≤ (j:ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.eq_or_lt_of_le hj with h | h
        · exact Or.inl (Fin.ext h.symm)
        · exact Or.inr (by omega)
      · rintro (h | h)
        · subst h; simp
        · omega
    rw [← Finset.sum_filter, hset, Finset.sum_insert (by simp)]
    rw [← Finset.sum_filter]
  have hmain : ∀ (n : ℕ) (hn : n < d), v ⟨n+1, by omega⟩ - v 0
      = -(∑ j : Fin d, (if n ≤ (j:ℕ) then edgeOf v (Fin.succ j) else 0)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hbase : v ⟨0+1, by omega⟩ - v 0 = edgeOf v 0 := by
        have h := hrot ⟨0, hn⟩
        have h0 : (Fin.castSucc ⟨0, hn⟩ : Fin (d+1)) = 0 := rfl
        have h1 : (Fin.succ ⟨0, hn⟩ : Fin (d+1)) = ⟨0+1, by omega⟩ := rfl
        rw [h0, h1] at h
        exact h.symm
      rw [hbase, he0]
      congr 1
    | succ n ih =>
      intro hn
      have hn' : n < d := Nat.lt_of_succ_lt hn
      have hstep : v ⟨n+1+1, by omega⟩ - v 0
          = (v ⟨n+1+1, by omega⟩ - v ⟨n+1, by omega⟩) + (v ⟨n+1, by omega⟩ - v 0) := by abel
      rw [hstep, ih hn']
      have hrot2 : v ⟨n+1+1, by omega⟩ - v ⟨n+1, by omega⟩ = edgeOf v (Fin.succ ⟨n, hn'⟩) := by
        have h := hrot ⟨n+1, hn⟩
        have h0 : (Fin.castSucc ⟨n+1, hn⟩ : Fin (d+1)) = ⟨n+1, by omega⟩ := rfl
        have h1 : (Fin.succ ⟨n+1, hn⟩ : Fin (d+1)) = ⟨n+1+1, by omega⟩ := rfl
        have h2 : (Fin.succ ⟨n, hn'⟩ : Fin (d+1)) = ⟨n+1, by omega⟩ := rfl
        rw [h0, h1] at h
        rw [h2]
        exact h.symm
      rw [hrot2, hsplit n hn']
      abel
  -- the matrix identity
  have hGdet : (Matrix.of (fun (j c : Fin d) => if (c:ℕ) ≤ (j:ℕ) then (-1:ℝ) else 0)).det
      = (-1 : ℝ) ^ d := by
    have htr : (Matrix.of (fun (j c : Fin d) => if (c:ℕ) ≤ (j:ℕ) then (-1:ℝ) else 0))ᵀ
        = Matrix.of (fun (j c : Fin d) => if (j:ℕ) ≤ (c:ℕ) then (-1:ℝ) else 0) := by
      ext i j; simp
    have hup : (Matrix.of (fun (j c : Fin d) => if (j:ℕ) ≤ (c:ℕ) then (-1:ℝ) else 0) : Matrix (Fin d) (Fin d) ℝ).IsUpperTriangular := by
      intro i j hij
      have h : ¬ ((i:ℕ) ≤ (j:ℕ)) := by
        have hlt : (j:ℕ) < (i:ℕ) := hij
        omega
      simp only [Matrix.of_apply]
      simp [h]
    rw [← Matrix.det_transpose, htr, Matrix.det_of_isUpperTriangular hup]
    simp
  have hmat : (Matrix.of fun (r : Fin d) (c : Fin d) => v (Fin.succ c) r - v 0 r)
      = edgeMatrix (edgeOf v)
        * Matrix.of (fun (j c : Fin d) => if (c:ℕ) ≤ (j:ℕ) then (-1:ℝ) else 0) := by
    ext r c
    have hcol := congrFun (hmain (c:ℕ) c.isLt) r
    have hs : (⟨(c:ℕ)+1, by omega⟩ : Fin (d+1)) = Fin.succ c := rfl
    rw [hs] at hcol
    have hcol2 : (∑ j : Fin d, edgeMatrix (edgeOf v) r j
        * (if (c:ℕ) ≤ (j:ℕ) then (-1:ℝ) else 0))
        = -((∑ j : Fin d, (if (c:ℕ) ≤ (j:ℕ) then edgeOf v (Fin.succ j) else 0)) r) := by
      rw [Finset.sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj : edgeMatrix (edgeOf v) r j = edgeOf v (Fin.succ j) r := rfl
      rw [hj]
      by_cases h : (c:ℕ) ≤ (j:ℕ) <;> simp [h]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [hcol2]
    exact hcol
  rw [simplexVolume, edgeVolume, hmat, Matrix.det_mul, hGdet, abs_mul]
  have : |(-1:ℝ) ^ d| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [this, mul_one]


end
end KiwiLean.S0141

#print axioms KiwiLean.S0141.simplexVolume_normalized
#print axioms KiwiLean.S0141.simplexVolume_eq_edgeVolume
#print axioms KiwiLean.S0141.edgeOf_ne_zero
