import KiwiLean.R412.LPCutPrecision

/-!
# R412: the LP work of one correction loop

The state budget records how many convex combinations could have
been taken so far, not a denominator inferred from a final successful
transcript. Thus calls made during a failing search are covered too.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {m n b A r f C : ℕ} {S : Type*} {x y z : Point m}
  {P : Point m → Prop} {lp : Point m → Point m} {meter : Point m → Point m × ℕ}

def total (m A : ℕ) := outer m A * inner m A

def width (m n b A : ℕ) := directionBits (solutionBits m n b A) A

structure Ledger (P : Point m → Prop) (lp : Point m → Point m)
    (meter : Point m → Point m × ℕ) (n b A C : ℕ) : Prop where
  dim : 0 < m
  bound : 0 < A
  oracle : LinearOracle P lp
  encoding : ∀ c, Encoded (lp c) (2^vertexBits m n b)
  count : ∀ c, (∀ i, Short (width m n b A) (c i)) →
    (meter c).1 = lp c ∧ (meter c).2 ≤ C

def iterBound (m n b A r : ℕ) :=
  let L := 2^vertexBits m n b
  L * (L*denominator m A)^r

structure Position (P : Point m → Prop) (n b A r : ℕ) (x : Point m) : Prop where
  feasible : P x
  encoded : Encoded x (iterBound m n b A r)

variable (H : Ledger P lp meter n b A C)

include H in
lemma Position.raise (X : Position P n b A r x) (h : r ≤ f) : Position P n b A f x := by
  refine ⟨X.feasible,X.encoded.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ h))⟩
  have := H.dim
  have := H.bound
  unfold denominator
  positivity

include H in
lemma Position.bits (X : Position P n b A r x) (h : r ≤ total m A) :
    ∀ j, Short (solutionBits m n b A + 1) (x j) := by
  have hh := (X.raise H h).encoded.mono (solution_bits m n b A)
  exact encoded_short hh (H.oracle.bounded x X.feasible)

include H in
lemma Position.step (X : Position P n b A r x) (c : Point m) :
    Position P n b A (r+1) (move x (lp c) (Adaptive.step m A)) := by
  obtain ⟨h,h',_⟩ := step_bounds H.dim H.bound
  refine ⟨H.oracle.convex _ _ _ X.feasible (H.oracle.feasible _) h.le h',?_⟩
  rw [iterBound,pow_succ,← mul_assoc]
  exact X.encoded.update (H.encoding _) H.dim H.bound

def measuredCorrect (meter : Point m → Point m × ℕ) (A : ℕ) (z : Point m) :
    ℕ → Point m → Option (Point m) × ℕ
  | 0, _ => (none,0)
  | f+1, x =>
    let v := meter (direction x z)
    if tolerance A < gap x z v.1 then
      let p := measuredCorrect meter A z f (move x v.1 (Adaptive.step m A))
      (p.1,v.2+p.2)
    else (some x,v.2)

include H in
theorem correct_charge (X : Position P n b A r x) (hr : r+f ≤ total m A)
    (hz : ∀ i, Short (targetBits (solutionBits m n b A) A) (z i)) :
    (measuredCorrect meter A z f x).1 = correct lp A z f x ∧
    (measuredCorrect meter A z f x).2 ≤ f*C ∧
    ∀ y, correct lp A z f x = some y → Position P n b A (r+f) y := by
  induction f generalizing r x with
  | zero => simp [measuredCorrect,correct]
  | succ f ih =>
    have hv := H.count _ (direction_short (X.bits H (by omega)) hz)
    rw [measuredCorrect,correct,hv.1,Nat.succ_mul,add_comm (f*C)]
    split
    · have hstep := X.step H (direction x z)
      obtain ⟨he,hc,hy⟩ := ih hstep (by omega)
      exact ⟨he,Nat.add_le_add hv.2 hc,fun y h => by
        rw [show r+(f+1) = r+1+f by omega]
        exact hy y h⟩
    exact ⟨rfl,hv.2.trans (Nat.le_add_right ..),fun y h =>
      (Option.some.inj h) ▸ X.raise H (Nat.le_add_right ..)⟩

#print axioms correct_charge
end KiwiLean.R412.Adaptive.ExactLP
