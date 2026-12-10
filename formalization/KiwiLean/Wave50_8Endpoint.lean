module

public import KiwiLean.Wave50_8Turn
public import KiwiLean.Wave50_8DivisorLimit
public import KiwiLean.Wave50_8Fringe
import Mathlib.Data.List.Intervals
public import Mathlib.Data.Fin.Rev

/-! The exact descent count when the only descending edge is at an endpoint. -/
public section

namespace KiwiLean.Wave50_8

open Equiv Wave50_8DivisorLimit

private theorem beta_first_lower {m : ℕ} (hm : 2 ≤ m) : m - 1 ≤ beta m {1} := by
  let D : Finset ℕ := {1}
  let W := {w : List ℕ // w.Perm (List.range m) ∧ w.Pairwise (respects (· ∈ D))}
  let pre (i : Fin (m - 1)) := List.range' 1 (i.val + 1)
  let post (i : Fin (m - 1)) := List.range' (1 + (i.val + 1)) (m - 1 - (i.val + 1))
  have hp {i x} (hx : x ∈ pre i) : 1 ≤ x ∧ x < 1 + (i.val + 1) :=
    List.mem_range'_1.mp hx
  have hq {i x} (hx : x ∈ post i) : 1 + (i.val + 1) ≤ x :=
    (List.mem_range'_1.mp hx).1
  have hs (i : Fin (m - 1)) : pre i ++ post i = List.range' 1 (m - 1) := by
    have hi := i.isLt
    have he : i.val + 1 + (m - 1 - (i.val + 1)) = m - 1 := by omega
    simpa only [pre, post, Nat.one_mul, he] using
      (List.range'_append (s := 1) (m := i.val + 1) (n := m - 1 - (i.val + 1)) (step := 1))
  have hperm (i : Fin (m - 1)) : (pre i ++ 0 :: post i).Perm (List.range m) := by
    have hr : List.range m = 0 :: List.range' 1 (m - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [List.range_eq_range', List.range'_succ]
      simp
    rw [hr, ← hs i]
    exact List.perm_middle
  have hvalid {a b : ℕ} (ha : 0 < a) (hab : a < b) : respects (· ∈ D) a b := by
    simp only [respects, D, Finset.mem_singleton]
    omega
  have hpair (i : Fin (m - 1)) : (pre i ++ 0 :: post i).Pairwise (respects (· ∈ D)) := by
    have hpre : (pre i).Pairwise (· < ·) := List.pairwise_lt_range' 1
    have hpost : (post i).Pairwise (· < ·) := List.pairwise_lt_range' 1
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · exact List.Pairwise.imp_of_mem (fun ha _ hab => hvalid (hp ha).1 hab) hpre
    · intro b hb
      have := hq hb
      simp only [respects, D, Finset.mem_singleton]
      omega
    · exact List.Pairwise.imp_of_mem (fun ha _ hab => hvalid (by have := hq ha; omega) hab) hpost
    · intro a ha b hb
      have hpa := hp ha
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only [respects, D, Finset.mem_singleton]
        omega
      · exact hvalid hpa.1 (hpa.2.trans_le (hq hb))
  let encode (i : Fin (m - 1)) : W := ⟨pre i ++ 0 :: post i, hperm i, hpair i⟩
  have hindex (i : Fin (m - 1)) : (encode i).val.idxOf 0 = i.val + 1 := by
    have hzero : 0 ∉ pre i := fun h => (by omega : ¬ 1 ≤ (0 : ℕ)) (hp h).1
    change (pre i ++ 0 :: post i).idxOf 0 = _
    rw [List.idxOf_append_of_notMem hzero, List.idxOf_cons_self, Nat.add_zero, List.length_range']
  have hinj : Function.Injective encode := by
    intro i j he
    have hf := congrArg (fun x : W => x.val.idxOf 0) he
    rw [hindex, hindex] at hf
    exact Fin.ext (by omega)
  have hcount := Nat.card_le_card_of_injective
    (fun i => (inverseWordsEquiv m (· ∈ D)).symm (encode i))
    ((inverseWordsEquiv m (· ∈ D)).symm.injective.comp hinj)
  simpa only [Nat.card_fin, beta, D] using hcount

private def reflected {m : ℕ} (p : Perm (Fin m)) : Perm (Fin m) :=
  Fin.revPerm.trans (p.trans Fin.revPerm)

private theorem reflected_involutive {m : ℕ} (p : Perm (Fin m)) :
    reflected (reflected p) = p := by
  apply Equiv.ext
  intro i
  change ((p (i.rev.rev)).rev).rev = p i
  simp

private theorem reflected_hasCuts {m : ℕ} {I : ℕ → Prop} {p : Perm (Fin m)} (hp : HasCuts I p) :
    HasCuts (fun cut => I (m - cut)) (reflected p) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have h : j.rev.val + 1 = i.rev.val := by simp only [Fin.val_rev]; omega
  have he : i.rev.val = m - j.val := by simp only [Fin.val_rev]; omega
  change (p j.rev).rev < (p i.rev).rev ↔ I (m-j.val)
  rw [Fin.rev_lt_rev, hp _ _ h, he]

private theorem beta_last_eq_first {m : ℕ} (hm : 2 ≤ m) :
    beta m {m - 1} = beta m {1} := by
  classical
  let lhs := {p : Perm (Fin m) // HasCuts (· ∈ ({m - 1} : Finset ℕ)) p}
  let rhs := {p : Perm (Fin m) // HasCuts (· ∈ ({1} : Finset ℕ)) p}
  have h₁ (p : lhs) : HasCuts (· ∈ ({1} : Finset ℕ)) (reflected p.val) := by
    intro i j hij
    rw [reflected_hasCuts p.property i j hij]
    simp only [Finset.mem_singleton]
    have hj := j.isLt
    omega
  have h₂ (p : rhs) : HasCuts (· ∈ ({m - 1} : Finset ℕ)) (reflected p.val) := by
    intro i j hij
    rw [reflected_hasCuts p.property i j hij]
    simp only [Finset.mem_singleton]
    have hj := j.isLt
    omega
  exact Nat.card_congr
    ({ toFun := fun p : lhs => (⟨reflected p.val, h₁ p⟩ : rhs)
       invFun := fun p : rhs => (⟨reflected p.val, h₂ p⟩ : lhs)
       left_inv := fun p => Subtype.ext (reflected_involutive p.val)
       right_inv := fun p => Subtype.ext (reflected_involutive p.val) } : lhs ≃ rhs)

/-- With a single left or right endpoint descent, the descent class has at
least one permutation for each slot of the exceptional endpoint. -/
theorem beta_endpoint_lower {m : ℕ} (hm : 2 ≤ m) (left : Bool) :
    m - 1 ≤ beta m {if left then 1 else m - 1} := by
  cases left
  · simpa only [Bool.false_eq_true, ite_false, beta_last_eq_first hm] using beta_first_lower hm
  · exact beta_first_lower hm

/-- A sole left or right endpoint descent has exactly (m-1) permutations. -/
theorem beta_endpoint {m : ℕ} (hm : 2 ≤ m) (left : Bool) :
    beta m {if left then 1 else m - 1} = m - 1 :=
  Nat.le_antisymm (beta_endpoint_upper hm left) (beta_endpoint_lower hm left)

private theorem choose_le_beta_block_turn {a c b : ℕ} (I : Finset ℕ) (hc : 0 < c)
    (hturn : a ∈ I ↔ a+c ∉ I) : (a + b).choose a ≤ beta (a+c+b) I := by
  have ha := beta_pos a I
  have hb := beta_pos b (suffixCuts I (a+c))
  calc
    (a + b).choose a = ((a + b).choose a * 1) * 1 := by simp
    _ ≤ (a + b).choose a * beta a I * beta b (suffixCuts I (a+c)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
    _ ≤ beta (a+c+b) I := beta_block_turn_lower I hc hturn

/-- The middle block at a one-edge turn is placed at its forced extreme.
The short side and long side can then be shuffled freely. -/
theorem beta_endpoint_shuffle_lower {m d : ℕ} {I : Finset ℕ} (hd : 0 < d) (hm : 3 ≤ m)
    (left : Bool) (hJ : scaledCuts d I = {if left then 1 else m - 1}) :
    (d * (m - 1)).choose d ≤ beta (m*d) I := by
  let b := (m - 2) * d
  have hsize : d + d + b = m * d := by
    calc
      d + d + b = ((m - 2) + 2) * d := by dsimp [b]; ring
      _ = m * d := by rw [show m - 2 + 2 = m by omega]
  have hsides : d + b = d * (m - 1) := by
    calc
      d + b = ((m - 2) + 1) * d := by dsimp [b]; ring
      _ = d * (m - 1) := by rw [show m - 2 + 1 = m - 1 by omega, Nat.mul_comm]
  have hcut (j : ℕ) : j ∈ scaledCuts d I ↔ d * j ∈ I := mem_scaledCuts_iff hd.ne'
  cases left
  · have hlt : b ∉ I := by
      rw [show b = d * (m - 2) by dsimp [b]; rw [Nat.mul_comm], ← hcut, hJ]
      simp only [Bool.false_eq_true, ite_false, Finset.mem_singleton]
      omega
    have hrt : b + d ∈ I := by
      rw [Nat.add_comm, hsides, ← hcut, hJ]
      simp
    have hturn : b ∈ I ↔ b + d ∉ I := iff_of_false hlt (not_not_intro hrt)
    have h := choose_le_beta_block_turn (a := b) (b := d) I hd hturn
    rwa [show b + d + d = m * d by omega, Nat.choose_symm_add, Nat.add_comm b d, hsides] at h
  · have hlt : d ∈ I := by
      rw [← Nat.mul_one d, ← hcut, hJ]
      simp
    have hrt : d + d ∉ I := by
      rw [← Nat.mul_two, ← hcut, hJ]
      simp
    have hturn : d ∈ I ↔ d + d ∉ I := iff_of_true hlt hrt
    have h := choose_le_beta_block_turn (a := d) (b := b) I hd hturn
    rwa [hsides, hsize] at h

#print axioms beta_endpoint
#print axioms beta_endpoint_shuffle_lower

end KiwiLean.Wave50_8
