import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Keeping all exact product relations with target −1

For finitely many unit labels, take logarithms, project ℚ-linearly
onto the rational multiples of πi, and clear the odd part of the
common denominator. This keeps every word with product −1, with no
bound on its length. It does not claim that signs alone suffice.
-/

namespace KiwiLean.R199.Dyadic

open Finset Complex Real
noncomputable section

private def turn (q : ℚ) : ℂ := Complex.exp ((q:ℂ) * (π * I))

private theorem preserve {f : ℂ →ₗ[ℚ] ℚ} (hf : f (π*I) = 1)
    {z : ℂ} (hz : Complex.exp z = -1) : turn (f z) = -1 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hz.trans exp_pi_mul_I.symm)
  have he : z = (1 + 2*n : ℤ) • ((π:ℂ)*I) := by
    rw [hn, zsmul_eq_mul]
    push_cast
    ring
  have fixed : (f z : ℂ) * (π * I) = z := by
    rw [he, map_zsmul, hf, zsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_intCast]
  rw [turn, fixed, hz]

private theorem dyadic {q : ℚ} {m k : ℕ} (h : q.den ∣ 2^k*m) :
    (turn q ^ m) ^ (2^(k+1) : ℕ) = 1 := by
  obtain ⟨b, hb⟩ := h
  have he : ((2:ℂ)^k*m) * (q:ℂ) = b * (q.num:ℂ) := by
    have mul : (((2^k*m:ℕ):ℚ)) * q = b * (q.num:ℚ) := by
      rw [hb, Nat.cast_mul, mul_comm (q.den:ℚ), mul_assoc, Rat.den_mul_eq_num]
    exact_mod_cast mul
  rw [turn, ← pow_mul, ← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I ((b:ℤ)*q.num) using 2
  push_cast
  rw [pow_succ, ← he]
  ring

private theorem turn_prod {ι : Type*} (q : ι → ℚ) (w : List ι) :
    (w.map (fun i => turn (q i))).prod = turn (w.map q).sum := by
  induction w with
  | nil => simp [turn]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons]
    simp only [turn, Rat.cast_add, add_mul, Complex.exp_add]

/-- Every exact −1 relation survives a single simultaneous projection
to roots of unity of common two-power order. -/
theorem project {ι : Type*} [Fintype ι] (z : ι → Circle) :
    ∃ (r : ℕ) (g : ι → ℂ), 1 ≤ r ∧ (∀ i, g i ^ (2^r : ℕ) = 1) ∧
      ∀ w : List ι, (w.map (fun i => (z i : ℂ))).prod = -1 →
        (w.map g).prod = -1 := by
  have nz : (π:ℂ)*I ∉ (⊥ : Submodule ℚ ℂ) := by
    exact fun h => (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      h
  obtain ⟨f, _, hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℂ) →ₗ[ℚ] ℚ) nz 1
  let L : ι → ℂ := fun i => (z i : ℂ).arg * I
  have logs (i : ι) : Complex.exp (L i) = (z i : ℂ) := by
    simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z i)
  let q := f ∘ L
  let D := ∏ i : ι, (q i).den
  have dne : D ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  obtain ⟨k, m, odd, fact⟩ := Nat.exists_eq_two_pow_mul_odd dne
  refine ⟨k+1, fun i => turn (q i) ^ m, Nat.succ_pos _, fun i => dyadic ?_, ?_⟩
  · rw [← fact]
    exact dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  intro w h
  have hl : Complex.exp (w.map L).sum = -1 := by
    rw [Complex.exp_list_sum, List.map_map]
    simpa only [Function.comp_def, logs] using h
  have eq := preserve hf hl
  rw [map_list_sum, List.map_map] at eq
  have one : (w.map (fun i => turn (q i))).prod = -1 := (turn_prod q w).trans eq
  have pm : (w.map (fun i => turn (q i) ^ m)).prod = (w.map (fun i => turn (q i))).prod ^ m := by
    clear h hl eq one
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]
  exact pm.trans (by rw [one, odd.neg_one_pow])

end
end KiwiLean.R199.Dyadic
