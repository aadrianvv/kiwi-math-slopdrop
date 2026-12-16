import KiwiLean.R412.GramEncoding
import KiwiLean.R412.BasicOptimum
import KiwiLean.R412.RowBits

/-!
# R412: the basic LP denominator is polynomial in bits

For m variables, n rows and s-bit coefficients, one common
denominator at a basic point is at most 2^(m(m+n+2s(m+2))).
The objective is arbitrary and does not enter this bound.
-/

set_option autoImplicit false
open Matrix Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive

def vertexBits (m n s : ℕ) := m*(m+n+2*s*(m+2))

theorem gram_bits (m n s : ℕ) :
    m.factorial * (n * (2^(s*(m+2)))^2)^m ≤ 2^vertexBits m n s := by
  calc
    _ ≤ (2^m)^m * (2^n * (2^(s*(m+2)))^2)^m :=
      Nat.mul_le_mul ((Nat.factorial_le_pow m).trans
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le m))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add]
      congr 1
      unfold vertexBits
      ring

namespace System

variable {ι : Type*} [Fintype ι] {m s : ℕ} {P : System ι m} {x : Point m}

theorem basic.encoded (hx : P.basic x) (hb : P.bits s) :
    Encoded x (2^vertexBits m (Fintype.card ι) s) := by
  choose d z b hd he hz using hb.clear
  let J := ↥(P.active x)
  let A : Matrix J (Fin m) ℤ := Matrix.of fun i j => z i.val j
  have hn : Fintype.card J ≤ Fintype.card ι := Fintype.card_subtype_le _
  have hh (i : J) (v : Point m) : (A.map rat *ᵥ v) i = d i.val * dot (P.row i.val) v := by
    change (∑ j, (z i.val j:ℚ)*v j) = _
    rw [dot,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [(hz i.val j).1,mul_assoc]
  apply Encoded.mono _ (gram_bits m (Fintype.card ι) s)
  apply gram_encoding A (fun i => b i.val) hn
  · intro i j
    change |z i.val j| ≤ _
    exact_mod_cast (hz i.val j).2
  · funext i
    rw [hh,active_eq.mp i.property]
    exact (he i.val).symm
  · intro v hv
    apply hx
    intro i hi
    have hu := congrFun hv (⟨i,hi⟩ : J)
    rw [hh] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast (hd i).ne')

theorem box.oracle (H : P.box) (hb : P.bits s) (hx : P.feasible x) :
    ∃ lp, LinearOracle P.feasible lp ∧ ∀ c, Encoded (lp c) (2^vertexBits m (Fintype.card ι) s) := by
  obtain ⟨lp,ho,he⟩ := H.basic_oracle hx
  exact ⟨lp,ho,fun c => (he c).encoded hb⟩

end System

end KiwiLean.R412.Adaptive
