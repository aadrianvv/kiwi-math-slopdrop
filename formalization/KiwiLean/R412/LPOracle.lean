import KiwiLean.R412.LPLexicographic
import Mathlib.Data.Nat.Log

/-!
# R412: the executable linear oracle

The objective width is read from the rational input, not supplied by
a witness. This oracle has precisely the interface of the adaptive
search. Its output has the original base-polytope denominator bound,
uniform over all objectives and independent of the number of restarts.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def inputBits (c : Point m) :=
  ∑ i, Nat.clog 2 ((c i).num.natAbs + (c i).den)

def oracle (P : System ι m) (order : List ι) (s : ℕ) (c : Point m) :=
  select P order (s + inputBits c) c

variable {P : System ι m} {order : List ι} {s : ℕ} {x c : Point m}

lemma inputBits_le (hc : ∀ i, Short s (c i)) : inputBits c ≤ m*(s+1) := by
  refine (sum_le_sum (g := fun _ => s+1) (fun i _ => ?_)).trans ?_
  · apply Nat.clog_le_of_le_pow
    have hu : (c i).num.natAbs ≤ 2^s := by
      exact_mod_cast (show ((c i).num.natAbs:ℤ) ≤ 2^s by simpa using (hc i).2)
    rw [pow_succ]
    have := (hc i).1
    omega
  simp

lemma input_short (s : ℕ) (c : Point m) (i : Fin m) : Short (s+inputBits c) (c i) := by
  have he : (c i).num.natAbs + (c i).den ≤ 2^(s+inputBits c) := by
    refine (Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (single_le_sum (f := fun j => Nat.clog 2 ((c j).num.natAbs + (c j).den))
      (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left ..)
  refine ⟨by omega,?_⟩
  have hh : (c i).num.natAbs ≤ 2^(s+inputBits c) := by omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

theorem oracle_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits s) (hx : P.feasible x) :
    LinearOracle P.feasible (oracle P order s) ∧ (∀ c, P.basic (oracle P order s c)) ∧
    ∀ c, Encoded (oracle P order s c) (2^vertexBits m (Fintype.card ι) s) := by
  have h (c : Point m) := select_spec ho hb
    (show P.bits (s+inputBits c) from fun i => ⟨(hs i).1.mono (Nat.le_add_right ..),
      fun j => ((hs i).2 j).mono (Nat.le_add_right ..)⟩) hx (input_short s c)
  exact ⟨⟨hb,fun _ _ _ hu hv ht ht' => hu.move hv ht ht',fun c => (h c).1,
    fun c => (h c).2.2⟩,fun c => (h c).2.1,fun c => (h c).2.1.encoded hs⟩

#print axioms oracle_spec
end KiwiLean.R412.Adaptive.ExactLP
