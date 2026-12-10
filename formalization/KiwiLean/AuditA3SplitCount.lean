module

public import KiwiLean.AuditA3Lift
public import KiwiLean.AuditA3Residues
public import KiwiLean.AuditA3Split
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact modular root count by residue classes

Each occupied class contributes the normalized root count of its degree-sized
scaled factor at the decreased precision.
-/

@[expose] public section
namespace KiwiLean.AuditA3

open Finset Polynomial

private def classRoots {p : ℕ} (i : Fin p) (n : ℕ) (f : ℤ[X]) : Finset ℕ :=
  (range (p^n)).filter fun y => (p : ℤ)^(n+1) ∣ f.eval ((i.val : ℤ) + (p : ℤ) * (y : ℤ))

private theorem rootCount_partition {p : ℕ} (hp : 0 < p) (n : ℕ) (f : ℤ[X]) :
    rootCount p (n+1) f = ∑ i : Fin p, (classRoots i n f).card := by
  rw [← card_sigma]
  unfold rootCount rootsMod
  symm
  apply card_bij' (fun w _ => p*w.2+w.1.val)
    (fun x _ => (⟨⟨x%p, Nat.mod_lt _ hp⟩, x/p⟩ : (i : Fin p) × ℕ))
  · intro w hw
    obtain ⟨_, hw⟩ := mem_sigma.mp hw
    obtain ⟨hy, hP⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · rw [pow_succ, Nat.mul_comm (p^n) p]
      exact (Nat.add_lt_add_left w.1.isLt _).trans_le
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p (mem_range.mp hy))
    · simpa only [Nat.cast_add, Nat.cast_mul, add_comm] using hP
  · intro x hx
    obtain ⟨hx, hP⟩ := mem_filter.mp hx
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
    · apply (Nat.div_lt_iff_lt_mul hp).mpr
      simpa only [pow_succ] using mem_range.mp hx
    · change (p : ℤ)^(n+1) ∣ f.eval (((x%p : ℕ) : ℤ) + (p : ℤ) * ((x/p : ℕ) : ℤ))
      rwa [add_comm ((x%p : ℕ) : ℤ), ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  · intro w _
    congr 1
    · exact Fin.val_inj.mp (by simp [Nat.mod_eq_of_lt w.1.isLt])
    · simp [Nat.mul_add_div hp, Nat.div_eq_of_lt w.1.isLt]
  · intro x _
    exact Nat.div_add_mod x p

private theorem classRoots_card_split {p : ℕ} (hp : p.Prime) (i : Fin p)
    (n : ℕ) (L : List ℤ) :
    (classRoots i n (splitPolynomial L)).card =
      if (residueRoots i L).length = 0 then 0 else
        p^(n-(n+1-(residueRoots i L).length)) *
          rootCount p (n+1-(residueRoots i L).length) (splitPolynomial (residueRoots i L)) := by
  by_cases h : (residueRoots i L).length = 0
  · rw [ite_eq_left h]
    have he : residueRoots i L = [] := List.length_eq_zero_iff.mp h
    have hc : classRoots i n (splitPolynomial L) = ∅ := by
      ext y
      simp only [classRoots, mem_filter, mem_range, eval_splitPolynomial, notMem_empty, iff_false]
      exact fun hy => split_eval_residue_empty hp i (y : ℤ) L (by omega) he hy.2
    rw [hc, card_empty]
  · rw [ite_eq_right h]
    have he : classRoots i n (splitPolynomial L) =
        (range (p^n)).filter (fun y : ℕ =>
          (p : ℤ)^(n+1-(residueRoots i L).length) ∣
            (splitPolynomial (residueRoots i L)).eval (y : ℤ)) := by
      ext y
      simp only [classRoots, mem_filter, eval_splitPolynomial, split_eval_residue hp]
    rw [he]
    exact count_lift p _ n (by omega) hp.pos _

/-- Exact ratio on passing from one precision to the previous residue digit. -/
theorem split_count_normalized {p : ℕ} (hp : p.Prime) (n : ℕ) (L : List ℤ) :
    (p : ℚ) * ((rootCount p (n+1) (splitPolynomial L) : ℚ) / (p : ℚ)^(n+1)) =
      ∑ i : Fin p, if (residueRoots i L).length = 0 then 0 else
        (rootCount p (n+1-(residueRoots i L).length) (splitPolynomial (residueRoots i L)) : ℚ) /
          (p : ℚ)^(n+1-(residueRoots i L).length) := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_succ]
  have cancel (x : ℚ) : (p : ℚ) * (x / ((p : ℚ)^n * p)) = x / (p : ℚ)^n := by
    field_simp [hpQ]
  rw [cancel, rootCount_partition hp.pos, Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [classRoots_card_split hp]
  by_cases h : (residueRoots i L).length = 0
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
    let s := n+1-(residueRoots i L).length
    have hs : s ≤ n := by dsimp [s]; omega
    change (p : ℚ)^(n-s) * _ / (p : ℚ)^n = _ / (p : ℚ)^s
    have he : (p : ℚ)^n = (p : ℚ)^(n-s) * (p : ℚ)^s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [he]
    field_simp [hpQ]

#print axioms split_count_normalized

end KiwiLean.AuditA3
