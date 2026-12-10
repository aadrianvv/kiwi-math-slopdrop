module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Primitive

@[expose] public section
namespace KiwiLean.Wave16_2

def reflected (n s : ℕ) (x : Fin n) : Fin n :=
  if h : x.val < min n s then ⟨min n s - 1 - x.val, by omega⟩ else x

theorem reflected_twice (n s : ℕ) (x : Fin n) : reflected n s (reflected n s x) = x := by
  apply Fin.ext
  by_cases h : x.val < min n s
  · have h' : min n s - 1 - x.val < min n s := by omega
    simp [reflected,h,h']; omega
  · simp [reflected,h]

def rev (n s : ℕ) : Equiv.Perm (Fin n) :=
  ⟨reflected n s,reflected n s,reflected_twice n s,reflected_twice n s⟩

theorem rev_val (n s : ℕ) (x : Fin n) :
    (rev n s x).val = if x.val < min n s then min n s - 1 - x.val else x.val := by
  change (reflected n s x).val = _
  by_cases h : x.val < min n s <;> simp [reflected,h]

@[simp] theorem rev_inv (n s : ℕ) : (rev n s)⁻¹ = rev n s := rfl

def group (n m k : ℕ) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {rev n n, rev n m, rev n k}

def comm (n m k : ℕ) : Equiv.Perm (Fin n) :=
  let P := rev n n * rev n m
  let Q := rev n n * rev n k
  P * Q * P⁻¹ * Q⁻¹

theorem revN_mem (n m k : ℕ) : rev n n ∈ group n m k := Subgroup.subset_closure (by simp)
theorem revM_mem (n m k : ℕ) : rev n m ∈ group n m k := Subgroup.subset_closure (by simp)
theorem revK_mem (n m k : ℕ) : rev n k ∈ group n m k := Subgroup.subset_closure (by simp)

theorem comm_mem (n m k : ℕ) : comm n m k ∈ group n m k := by
  let G := group n m k
  have hp := G.mul_mem (revN_mem n m k) (revM_mem n m k)
  have hq := G.mul_mem (revN_mem n m k) (revK_mem n m k)
  exact G.mul_mem (G.mul_mem (G.mul_mem hp hq) (G.inv_mem hp)) (G.inv_mem hq)

end KiwiLean.Wave16_2
