import KiwiLean.R412.BasicLP
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# R412: clearing the denominators of each rational constraint

The bit bound is on the input numerator and denominator of each
coefficient, including the right side. A separate positive multiplier
for each row suffices. No product over adaptive objective values or
even over distinct base-polytope rows is used.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive

def Short (s : ℕ) (q : ℚ) := q.den ≤ 2^s ∧ |q.num| ≤ (2:ℤ)^s

theorem Short.bound {s : ℕ} {q : ℚ} (hq : Short s q) : |q| ≤ (2:ℚ)^s := by
  have hh : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hu : |q| * q.den ≤ (2:ℚ)^s := by
    rw [← abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ q.den),← abs_mul,Rat.mul_den_eq_num]
    exact_mod_cast hq.2
  exact (le_mul_of_one_le_right (abs_nonneg _) hh).trans hu

theorem clear_entries {J : Type*} [Fintype J] {s : ℕ} (a : J → ℚ) (ha : ∀ i, Short s (a i)) :
    ∃ (d : ℕ) (z : J → ℤ), 0 < d ∧
      ∀ i, (z i : ℚ) = d*a i ∧ |z i| ≤ (2:ℤ)^(s*(Fintype.card J+1)) := by
  let d := ∏ i, (a i).den
  have hd : 0 < d := prod_pos fun i _ => (a i).den_pos
  have he : d ≤ (2^s)^Fintype.card J := by
    simpa using prod_le_prod (s := univ) (f := fun i => (a i).den) (g := fun _ => 2^s)
      (fun i _ => (ha i).1)
  have hc (i : J) : ∃ v : ℤ, (v:ℚ) = d*a i := by
    obtain ⟨k,hk⟩ : (a i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(a i).num*k,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using hc
  refine ⟨d,z,hd,fun i => ⟨hz i,?_⟩⟩
  have hb : |(z i:ℚ)| ≤ (2:ℚ)^(s*(Fintype.card J+1)) := by
    rw [hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_mul,pow_succ]
    exact mul_le_mul (by exact_mod_cast he) (ha i).bound (abs_nonneg _) (by positivity)
  exact_mod_cast hb

namespace System

variable {ι : Type*} {m s : ℕ} {P : System ι m}

def bits (P : System ι m) (s : ℕ) :=
  ∀ i, Short s (P.rhs i) ∧ ∀ j, Short s (P.row i j)

theorem bits.clear (H : P.bits s) (i : ι) :
    ∃ (d : ℕ) (z : Fin m → ℤ) (b : ℤ), 0 < d ∧ (b:ℚ) = d*P.rhs i ∧
      ∀ j, (z j : ℚ) = d*P.row i j ∧ |z j| ≤ (2:ℤ)^(s*(m+2)) := by
  let f : Option (Fin m) → ℚ := fun j => j.elim (P.rhs i) (P.row i)
  have hf : ∀ j, Short s (f j)
    | none => (H i).1
    | some j => (H i).2 j
  obtain ⟨d,z,hd,hz⟩ := clear_entries f hf
  rw [Fintype.card_option,Fintype.card_fin] at hz
  exact ⟨d,fun j => z (some j),z none,hd,(hz none).1,fun j => hz (some j)⟩

end System

end KiwiLean.R412.Adaptive
