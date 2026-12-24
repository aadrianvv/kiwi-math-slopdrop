import KiwiLean.S0141.Volume
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# S0141: Lassak's simplex-cycle inequality

For a convex body `K = {x | N x ≤ 1}` with gauge `N` in `ℝ^d`, and any upper bound `M`
for the `d`-volumes of the simplices inside `K`, the normed cyclic edge lengths of any
nondegenerate `d`-simplex `S` satisfy

`(∑ i, N (v_{i+1} - v_i))^d ≥ (d+1)^(d+1) vol(S)/M`,

equivalently `∑ i, ℓ i ≥ (d+1)^((d+1)/d) (vol(S)/M)^(1/d)`. In the plane this gives
`3√3 ≤ perim_N(S)` for every maximum-area triangle of a norm unit disk.
-/

namespace KiwiLean.S0141

open Finset Matrix

noncomputable section

variable {d : ℕ}

/-- **Lassak's simplex-cycle inequality.** For a convex body `K = {x | N x ≤ 1}` with
gauge `N` in `ℝ^d` and any upper bound `M` for the `d`-volumes of its simplices, the normed
cyclic edge lengths of any nondegenerate `d`-simplex `S` satisfy
`(d+1)^(d+1) vol(S)/M ≤ (∑ i, ℓ i)^d`. -/
theorem lassak_simplex_cycle_pos
    (hd : 0 < d)
    (N : Pt d → ℝ)
    (_hN0 : N 0 = 0)
    (_hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (_hNconv : Convex ℝ {x : Pt d | N x ≤ 1})
    (v : Fin (d+1) → Pt d)
    (hpos : ∀ i, 0 < N (edgeOf v i))
    (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ w : Fin (d+1) → Pt d, (∀ i, N (w i) ≤ 1) → simplexVolume w ≤ M) :
    ((d:ℝ)+1) ^ (d+1) * simplexVolume v / M ≤ (∑ i, N (edgeOf v i)) ^ d := by
  classical
  set ℓ : Fin (d+1) → ℝ := fun i => N (edgeOf v i) with hℓdef
  set u : Fin (d+1) → Pt d := fun i => (ℓ i)⁻¹ • edgeOf v i with hudef
  have hℓ : ∀ i, 0 < ℓ i := hpos
  have huK : ∀ i, N (u i) ≤ 1 := by
    intro i
    have h1 : N (u i) = 1 := by
      rw [hudef]
      rw [hNsmul (ℓ i)⁻¹ (le_of_lt (inv_pos.mpr (hℓ i)))]
      exact inv_mul_cancel₀ (ne_of_gt (hℓ i))
    linarith
  have huM : simplexVolume u ≤ M := hM u huK
  have hid : simplexVolume u = edgeVolume (edgeOf v) * ((∑ i, ℓ i) / ∏ i, ℓ i) :=
    simplexVolume_normalized (edgeOf v) (sum_edgeOf v) ℓ hℓ
  have hve : simplexVolume v = edgeVolume (edgeOf v) := simplexVolume_eq_edgeVolume v
  have hLpos : 0 < ∑ i, ℓ i := Finset.sum_pos (fun i _ => hℓ i) ⟨0, Finset.mem_univ 0⟩
  have hPpos : 0 < ∏ i, ℓ i := Finset.prod_pos (fun i _ => hℓ i)
  have hdpos : (0:ℝ) < (d:ℝ) + 1 := by positivity
  -- Step 1: `vol(S) · (L / P) ≤ M`
  have hstep1 : edgeVolume (edgeOf v) * ((∑ i, ℓ i) / ∏ i, ℓ i) ≤ M := by
    rw [← hid]; exact huM
  -- Step 2: `vol(S) / M ≤ P / L`
  have hAL : edgeVolume (edgeOf v) * (∑ i, ℓ i) ≤ M * (∏ i, ℓ i) := by
    have h1 := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hPpos)
    rwa [show edgeVolume (edgeOf v) * ((∑ i, ℓ i) / ∏ i, ℓ i) * (∏ i, ℓ i)
        = edgeVolume (edgeOf v) * (∑ i, ℓ i) by field_simp] at h1
  have hstep2 : simplexVolume v / M ≤ (∏ i, ℓ i) / (∑ i, ℓ i) := by
    rw [hve, div_le_iff₀ hMpos]
    rw [show (∏ i, ℓ i) / (∑ i, ℓ i) * M = (M * ∏ i, ℓ i) / (∑ i, ℓ i) by field_simp]
    rw [le_div_iff₀ hLpos]
    linarith [hAL]
  -- Step 3: AM–GM
  have hAMGM : (∏ i, ℓ i) ≤ ((∑ i, ℓ i) / ((d:ℝ)+1)) ^ (d+1) := by
    have hsum1 : (∑ _i : Fin (d+1), ((d:ℝ)+1)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((d+1 : ℕ) : ℝ) = (d:ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin (d+1))), (0:ℝ) ≤ ((d:ℝ)+1)⁻¹ :=
      fun i _ => by positivity
    have hgm := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin (d+1))))
      (w := fun _ => ((d:ℝ)+1)⁻¹) (z := ℓ) hw hsum1 (fun i _ => le_of_lt (hℓ i))
    have h2 : (∑ i : Fin (d+1), ((d:ℝ)+1)⁻¹ * ℓ i) = (∑ i, ℓ i) / ((d:ℝ)+1) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rw [h2] at hgm
    have hprod : (∏ i : Fin (d+1), ℓ i ^ (((d:ℝ)+1)⁻¹)) ^ (d+1) = ∏ i, ℓ i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hcast : ((↑(d+1) : ℝ))⁻¹ = ((↑d : ℝ) + 1)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [← hcast]
      exact Real.rpow_inv_natCast_pow (le_of_lt (hℓ i)) (Nat.succ_ne_zero d)
    rw [← hprod]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (le_of_lt (hℓ i)) _)) hgm (d+1)
  have hstep3 : (∏ i, ℓ i) / (∑ i, ℓ i) ≤ (∑ i, ℓ i) ^ d / ((d:ℝ)+1) ^ (d+1) := by
    have hdiv := div_le_div_of_nonneg_right hAMGM (le_of_lt hLpos)
    have heq : (((∑ i, ℓ i) / ((d:ℝ)+1)) ^ (d+1)) / (∑ i, ℓ i)
        = (∑ i, ℓ i) ^ d / ((d:ℝ)+1) ^ (d+1) := by
      rw [div_pow]
      field_simp
      ring
    rwa [heq] at hdiv
  -- Combine
  have h4 : simplexVolume v / M ≤ (∑ i, ℓ i) ^ d / ((d:ℝ)+1) ^ (d+1) := le_trans hstep2 hstep3
  have hD : (0:ℝ) < ((d:ℝ)+1) ^ (d+1) := by positivity
  have hgoal : ((d:ℝ)+1) ^ (d+1) * simplexVolume v / M
      = ((d:ℝ)+1) ^ (d+1) * (simplexVolume v / M) := by ring
  rw [hgoal]
  calc ((d:ℝ)+1) ^ (d+1) * (simplexVolume v / M)
      ≤ ((d:ℝ)+1) ^ (d+1) * ((∑ i, ℓ i) ^ d / ((d:ℝ)+1) ^ (d+1)) :=
        mul_le_mul_of_nonneg_left h4 (le_of_lt hD)
    _ = (∑ i, ℓ i) ^ d := by field_simp


theorem lassak_simplex_cycle
    (hd : 0 < d)
    (N : Pt d → ℝ)
    (_hN0 : N 0 = 0)
    (hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (_hNconv : Convex ℝ {x : Pt d | N x ≤ 1})
    (v : Fin (d+1) → Pt d)
    (hnd : (Matrix.of fun (r : Fin d) (c : Fin d) => v (Fin.succ c) r - v 0 r).det ≠ 0)
    (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ w : Fin (d+1) → Pt d, (∀ i, N (w i) ≤ 1) → simplexVolume w ≤ M) :
    ((d:ℝ)+1) ^ (d+1) * simplexVolume v / M ≤ (∑ i, N (edgeOf v i)) ^ d :=
  lassak_simplex_cycle_pos hd N _hN0 hNpos hNsmul _hNconv v
    (fun i => hNpos _ (edgeOf_ne_zero hd v hnd i)) M hMpos hM

/-- The ranked root form of Lassak's simplex-cycle inequality:
`∑ i, ℓ i ≥ (d+1)^{(d+1)/d} (vol(S)/M)^{1/d}`. -/
theorem lassak_simplex_cycle_rpow
    (hd : 0 < d)
    (N : Pt d → ℝ)
    (hN0 : N 0 = 0)
    (hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hNconv : Convex ℝ {x : Pt d | N x ≤ 1})
    (v : Fin (d+1) → Pt d)
    (hnd : (Matrix.of fun (r : Fin d) (c : Fin d) => v (Fin.succ c) r - v 0 r).det ≠ 0)
    (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ w : Fin (d+1) → Pt d, (∀ i, N (w i) ≤ 1) → simplexVolume w ≤ M) :
    ((((d:ℝ)+1) ^ (d+1)) * simplexVolume v / M) ^ ((d:ℝ)⁻¹) ≤ ∑ i, N (edgeOf v i) := by
  classical
  have hmain := lassak_simplex_cycle hd N hN0 hNpos hNsmul hNconv v hnd M hMpos hM
  have hℓ : ∀ i, 0 < N (edgeOf v i) := fun i => hNpos _ (edgeOf_ne_zero hd v hnd i)
  have hL : (0:ℝ) < ∑ i, N (edgeOf v i) := Finset.sum_pos (fun i _ => hℓ i) ⟨0, Finset.mem_univ 0⟩
  have hC : (0:ℝ) ≤ ((d:ℝ)+1) ^ (d+1) * simplexVolume v / M := by
    have h1 : (0:ℝ) ≤ simplexVolume v := by rw [simplexVolume]; positivity
    positivity
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  rw [Real.rpow_inv_le_iff_of_pos hC (le_of_lt hL) hdR, Real.rpow_natCast]
  exact hmain

/-- In the plane, every maximum-area triangle of a norm unit disk has norm perimeter at
least `3√3`, sharp for the Euclidean disk. -/
theorem triangle_perimeter_ge_three_sqrt_three
    (N : Pt 2 → ℝ)
    (hN0 : N 0 = 0)
    (hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hNconv : Convex ℝ {x : Pt 2 | N x ≤ 1})
    (v : Fin 3 → Pt 2)
    (hnd : (Matrix.of fun (r : Fin 2) (c : Fin 2) => v (Fin.succ c) r - v 0 r).det ≠ 0)
    (hmax : ∀ w : Fin 3 → Pt 2, (∀ i, N (w i) ≤ 1) → simplexVolume w ≤ simplexVolume v)
    (hvol : 0 < simplexVolume v) :
    3 * Real.sqrt 3 ≤ ∑ i, N (edgeOf v i) := by
  classical
  have hmain := lassak_simplex_cycle (d := 2) (by norm_num) N hN0 hNpos hNsmul hNconv v hnd
    (simplexVolume v) hvol hmax
  have hL : (0:ℝ) ≤ ∑ i, N (edgeOf v i) :=
    Finset.sum_nonneg (fun i _ => le_of_lt (hNpos _ (edgeOf_ne_zero (by norm_num) v hnd i)))
  have h27 : (27:ℝ) ≤ (∑ i, N (edgeOf v i)) ^ 2 := by
    have h := hmain
    have h1 : (((2 : ℕ) : ℝ) + 1) ^ (2 + 1) * simplexVolume v / simplexVolume v
        = (((2 : ℕ) : ℝ) + 1) ^ (2 + 1) := by
      rw [mul_div_assoc, div_self (ne_of_gt hvol), mul_one]
    rw [h1] at h
    have h2 : (((2 : ℕ) : ℝ) + 1) ^ (2 + 1) = 27 := by norm_num
    rw [h2] at h
    exact h
  have hsq : (3 * Real.sqrt 3)^2 = 27 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [h27, hsq, Real.sqrt_nonneg 3, hL]

end
end KiwiLean.S0141

#print axioms KiwiLean.S0141.lassak_simplex_cycle
#print axioms KiwiLean.S0141.lassak_simplex_cycle_rpow
#print axioms KiwiLean.S0141.triangle_perimeter_ge_three_sqrt_three
