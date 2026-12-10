import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Exact finite arithmetic of the P3a onset results for (1, 2, 32)

This replaces the theorem-critical finite checks in `verify_125.py` by
kernel proofs. The reduction from arbitrary representing sets to finite
Boolean cover budgets (using radial orders and cyclotomic factors) and
the lift from covers to representation functions are separate inputs.
-/
namespace KiwiLean.FlagshipP3aOnset

abbrev Vec := ℤ × ℤ × ℤ

/-- Coordinate recurrence for powers of x modulo x³−x²+1. -/
def powerResidue : ℕ → Vec
  | 0 => (1,0,0)
  | j+1 => let (a,b,c) := powerResidue j; (-c,a,b+c)

def vplus (u v : Vec) : Vec := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)

def mass (L : List ℕ) : Vec := L.foldr (fun j acc => vplus (powerResidue j) acc) (0,0,0)

def cost (L : List ℕ) : ℕ := (L.map (fun j => 2^j)).sum

def compatible (L : List ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ j, T j + (if 1≤j then T (j-1) else 0) +
            (if 5≤j then T (j-5) else 0) = 1 + (L.count j : ℤ)

def BooleanCover (L : List ℕ) : Prop :=
  ∃ T : ℕ → ℤ, (∀ j, T j = 0 ∨ T j = 1) ∧ compatible L T

private theorem finite_two : ∀ a b : Fin 9, a≤b →
    cost [a.val,b.val] ≤ 66 → mass [a.val,b.val] = (0,0,-1) →
    [a.val,b.val] = [1,6] := by decide +kernel

private theorem finite_three : ∀ a b c : Fin 9, a≤b → b≤c →
    cost [a.val,b.val,c.val] ≤ 296 → mass [a.val,b.val,c.val] = (0,0,-1) →
    [a.val,b.val,c.val] = [1,4,7] ∨ [a.val,b.val,c.val] = [3,5,8] := by decide +kernel

private theorem finite_four : ∀ a b c d : Fin 9, a≤b → b≤c → c≤d →
    cost [a.val,b.val,c.val,d.val] ≤ 166 → mass [a.val,b.val,c.val,d.val] = (0,0,-1) →
    [a.val,b.val,c.val,d.val] = [1,2,5,7] := by decide +kernel

private theorem small_index {i : ℕ} (hi : 2^i ≤ 296) : i < 9 := by
  by_contra! h
  have hh : 2^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) h
  exact (by decide : ¬ 2^9 ≤ 296) (hh.trans hi)

theorem exact_two {a b : ℕ} (hab : a≤b) (hcost : cost [a,b] ≤ 66)
    (hmass : mass [a,b] = (0,0,-1)) : [a,b] = [1,6] := by
  have hs := hcost
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs
  have h0a : 0 ≤ (2:ℕ)^a := Nat.zero_le _
  have h0b : 0 ≤ (2:ℕ)^b := Nat.zero_le _
  have ha := small_index (i:=a) (by omega)
  have hb := small_index (i:=b) (by omega)
  exact finite_two ⟨a,ha⟩ ⟨b,hb⟩ hab hcost hmass

private theorem reject_one_four_seven : ¬ BooleanCover [1,4,7] := by
  rintro ⟨T, hb, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [List.count_cons] at h0 h1 h2 h3 h4 h5
  rcases hb 5 with hf | hf <;> omega

theorem exact_three {a b c : ℕ} (hab : a≤b) (hbc : b≤c) (hcost : cost [a,b,c] ≤ 296)
    (hmass : mass [a,b,c] = (0,0,-1)) (hcov : BooleanCover [a,b,c]) :
    [a,b,c] = [3,5,8] := by
  have hs := hcost
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs
  have h0a : 0 ≤ (2:ℕ)^a := Nat.zero_le _
  have h0b : 0 ≤ (2:ℕ)^b := Nat.zero_le _
  have h0c : 0 ≤ (2:ℕ)^c := Nat.zero_le _
  have ha := small_index (i:=a) (by omega)
  have hb := small_index (i:=b) (by omega)
  have hc := small_index (i:=c) (by omega)
  rcases finite_three ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ hab hbc hcost hmass with hh | hh
  · rw [hh] at hcov
    exact (reject_one_four_seven hcov).elim
  · exact hh

theorem exact_four {a b c d : ℕ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hcost : cost [a,b,c,d] ≤ 166) (hmass : mass [a,b,c,d] = (0,0,-1)) :
    [a,b,c,d] = [1,2,5,7] := by
  have hs := hcost
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs
  have h0a : 0 ≤ (2:ℕ)^a := Nat.zero_le _
  have h0b : 0 ≤ (2:ℕ)^b := Nat.zero_le _
  have h0c : 0 ≤ (2:ℕ)^c := Nat.zero_le _
  have h0d : 0 ≤ (2:ℕ)^d := Nat.zero_le _
  have ha := small_index (i:=a) (by omega)
  have hb := small_index (i:=b) (by omega)
  have hc := small_index (i:=c) (by omega)
  have hd := small_index (i:=d) (by omega)
  exact finite_four ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ hab hbc hcd hcost hmass

private def cover (r a b : ℕ) (j : ℕ) : ℤ :=
  if j%3 = r ∨ j = a ∨ j = b then 1 else 0

private theorem cover_boolean (r a b j : ℕ) :
    cover r a b j = 0 ∨ cover r a b j = 1 := by
  unfold cover
  split_ifs <;> simp

theorem witness_two : BooleanCover [1,6] ∧ mass [1,6] = (0,0,-1) ∧
    cost [1,6] = 66 := by
  refine ⟨⟨cover 0 1 1, cover_boolean 0 1 1, ?_⟩,by decide +kernel,by decide +kernel⟩
  intro j
  simp only [cover,List.count_cons,List.count_nil,beq_iff_eq]
  split_ifs <;> omega

theorem witness_three : BooleanCover [3,5,8] ∧ mass [3,5,8] = (0,0,-1) ∧
    cost [3,5,8] = 296 := by
  refine ⟨⟨cover 2 0 3, cover_boolean 2 0 3, ?_⟩,by decide +kernel,by decide +kernel⟩
  intro j
  simp only [cover,List.count_cons,List.count_nil,beq_iff_eq]
  split_ifs <;> omega

theorem witness_four : BooleanCover [1,2,5,7] ∧ mass [1,2,5,7] = (0,0,-1) ∧
    cost [1,2,5,7] = 166 := by
  refine ⟨⟨cover 1 0 2, cover_boolean 1 0 2, ?_⟩,by decide +kernel,by decide +kernel⟩
  intro j
  simp only [cover,List.count_cons,List.count_nil,beq_iff_eq]
  split_ifs <;> omega

theorem compatible_unique {L : List ℕ} {S T : ℕ → ℤ}
    (hs : compatible L S) (ht : compatible L T) : S = T := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e1 : (if 1≤j then S (j-1) else 0) = (if 1≤j then T (j-1) else 0) := by
      split_ifs with h
      · exact ih _ (by omega)
      · rfl
    have e5 : (if 5≤j then S (j-5) else 0) = (if 5≤j then T (j-5) else 0) := by
      split_ifs with h
      · exact ih _ (by omega)
      · rfl
    have he := hs j
    rw [e1,e5] at he
    have hh := ht j
    omega

#print axioms exact_two
#print axioms exact_three
#print axioms exact_four
#print axioms witness_two
#print axioms witness_three
#print axioms witness_four
#print axioms compatible_unique

end KiwiLean.FlagshipP3aOnset
