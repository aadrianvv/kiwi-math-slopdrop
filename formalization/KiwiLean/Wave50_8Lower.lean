import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Hom.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

/-! # The sharp lower-bound family for Elizalde–Troyka (Wave 50.8)

For every size at least two, a permutation with descent set exactly {1}
(in the question's one-based indexing) is determined by its first entry.
Exactly one such permutation is a full cycle. The uniform upper bound and
the large odd-size maximum are not addressed here.
-/

namespace KiwiLean.Wave50_8Lower
open Equiv Equiv.Perm

def FirstOnly {n : ℕ} (p : Perm (Fin (n+2))) : Prop :=
  p (0 : Fin (n+1)).succ < p 0 ∧ StrictMono (fun i : Fin (n+1) => p i.succ)

theorem first_only_iff_adjacent {n} (p : Perm (Fin (n+2))) :
    FirstOnly p ↔ ∀ i : Fin (n+1), (p i.succ < p i.castSucc ↔ i = 0) := by
  constructor
  · intro ⟨h0,ht⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have hJ : j.castSucc < j.succ := by change j.val < j.val+1; omega
      have hh := ht hJ
      have hleft : j.castSucc.succ = j.succ.castSucc := by ext; rfl
      simpa only [hleft, Fin.succ_ne_zero, iff_false] using hh.not_gt
  · intro h
    refine ⟨?_,Fin.strictMono_iff_lt_succ.mpr (fun j => ?_)⟩
    · simpa using (h 0).mpr rfl
    · have hh := (h j.succ).not.mpr (Fin.succ_ne_zero j)
      have hd : j.castSucc.succ ≠ j.succ.succ := by
        intro he
        have hval := congrArg Fin.val he
        simp only [Fin.val_succ, Fin.val_castSucc] at hval
        omega
      have hleft : j.castSucc.succ = j.succ.castSucc := by ext; rfl
      exact lt_of_le_of_ne (by rw [hleft]; exact le_of_not_gt hh)
        (fun he => hd (p.injective he))

def front {n : ℕ} (a : Fin (n+2)) : Perm (Fin (n+2)) :=
  (Fin.cycleRange a)⁻¹

private lemma front_zero {n} (a : Fin (n+2)) : front a 0 = a := by
  apply (Fin.cycleRange a).injective
  change (Fin.cycleRange a) ((Fin.cycleRange a).symm 0) = (Fin.cycleRange a) a
  rw [apply_symm_apply, Fin.cycleRange_of_le (le_refl a)]
  simp

private lemma front_succ_val {n} (a : Fin (n+2)) (i : Fin (n+1)) :
    (front a i.succ).val = if i.val < a.val then i.val else i.val+1 := by
  by_cases h : i.val < a.val
  · let j : Fin (n+2) := ⟨i.val,by omega⟩
    have hj : j < a := h
    have hf : Fin.cycleRange a j = i.succ := by
      rw [Fin.cycleRange_of_le hj.le, ite_eq_right hj.ne]
      apply Fin.ext
      have hj' : j.val < (Fin.last (n+1)).val := hj.trans_le (Fin.le_last a)
      exact Fin.val_add_one_of_lt hj'
    rw [ite_eq_left h, ← hf]
    change ((Fin.cycleRange a).symm (Fin.cycleRange a j)).val = i.val
    rw [symm_apply_apply]
  · have hj : a < i.succ := by change a.val < i.val+1; omega
    have hf := Fin.cycleRange_of_gt hj
    rw [ite_eq_right h, ← hf]
    change ((Fin.cycleRange a).symm (Fin.cycleRange a i.succ)).val = i.val+1
    rw [symm_apply_apply,Fin.val_succ]

theorem front_first {n} {a : Fin (n+2)} (ha : 0 < a) : FirstOnly (front a) := by
  constructor
  · rw [front_zero]
    change (front a (0 : Fin (n+1)).succ).val < a.val
    rw [front_succ_val]
    have h : (0 : Fin (n+1)).val < a.val := ha
    rw [ite_eq_left h]
    exact h
  · intro i j h
    change (front a i.succ).val < (front a j.succ).val
    rw [front_succ_val,front_succ_val]
    have hh : i.val < j.val := h
    split_ifs <;> omega

private lemma tail_range {n} (p : Perm (Fin (n+2))) :
    Set.range (fun i : Fin (n+1) => p i.succ) = {y | y ≠ p 0} := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩ he
    exact Fin.succ_ne_zero i (p.injective he)
  · intro h
    have he : p.symm y ≠ 0 := by
      intro hh
      apply h
      rw [← hh, p.apply_symm_apply]
    have hy : p (p.symm y) = y := p.apply_symm_apply y
    generalize p.symm y = i at he hy
    refine Fin.cases ?_ (fun j => ?_) i he hy
    · exact fun hz _ => (hz rfl).elim
    · exact fun _ hh => ⟨j,hh⟩

private lemma front_classification {n} {p : Perm (Fin (n+2))} (hp : FirstOnly p) :
    p = front (p 0) := by
  have ha : 0 < p 0 := (Fin.zero_le _).trans_lt hp.1
  have hm := (front_first ha).2
  have htail := hp.2.eq_of_range_eq hm (by rw [tail_range,tail_range,front_zero])
  apply Equiv.ext
  intro i
  exact Fin.cases (front_zero _).symm (congrFun htail) i

/-- All the permitted first entries, other than zero. -/
noncomputable def firstOnlyEquiv (n : ℕ) :
    {p : Perm (Fin (n+2)) // FirstOnly p} ≃ Fin (n+1) where
  toFun p := ⟨(p.val 0).val-1, by have := (p.val 0).isLt; omega⟩
  invFun i := ⟨front i.succ,front_first (by change 0 < i.val + 1; omega)⟩
  left_inv p := by
    have hp : 0 < p.val 0 := (Fin.zero_le _).trans_lt p.property.1
    apply Subtype.ext
    have hx : (⟨(p.val 0).val-1, by have := (p.val 0).isLt; omega⟩ : Fin (n+1)).succ =
        p.val 0 := by
      apply Fin.ext
      change ((p.val 0).val-1)+1=(p.val 0).val
      have hh : 0 < (p.val 0).val := hp
      omega
    change front _ = p.val
    rw [hx, ← front_classification p.property]
  right_inv i := by
    apply Fin.ext
    change (front i.succ 0).val - 1 = i.val
    rw [front_zero]
    simp

theorem first_only_count (n : ℕ) :
    Nat.card {p : Perm (Fin (n+2)) // FirstOnly p} = n+1 := by
  simp [Nat.card_congr (firstOnlyEquiv n)]

private lemma front_last_cycleType (n : ℕ) :
    (front (Fin.last (n+1))).cycleType = {n+2} := by
  have hp : Fin.cycleRange (Fin.last (n+1)) = finRotate (n+2) := by
    ext i
    rw [Fin.cycleRange_of_le i.le_last]
    by_cases h : i = Fin.last (n+1)
    · rw [ite_eq_left h,h,finRotate_last]
    · rw [ite_eq_right h,finRotate_apply]
  rw [front,hp,cycleType_inv,cycleType_finRotate]

private lemma first_cycle_unique {n} {p : Perm (Fin (n+2))} (hp : FirstOnly p)
    (hc : p.cycleType = {n+2}) : p = front (Fin.last (n+1)) := by
  have hs : p.support.card = n+2 := by
    rw [← sum_cycleType,hc,Multiset.sum_singleton]
  have hs' : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hs)
  have hn : p 0 = Fin.last (n+1) := by
    by_contra he
    have hlt : p 0 < Fin.last (n+1) := lt_of_le_of_ne (Fin.le_last _) he
    have hmem : Fin.last (n+1) ∈ p.support := hs' ▸ Finset.mem_univ _
    apply (mem_support.mp hmem)
    rw [front_classification hp]
    have hct := Fin.cycleRange_of_gt hlt
    change (Fin.cycleRange (p 0)).symm (Fin.last (n+1)) = Fin.last (n+1)
    exact (Equiv.symm_apply_eq _).2 hct.symm
  exact (front_classification hp).trans (congrArg front hn)

theorem first_cycle_count (n : ℕ) :
    Nat.card {p : Perm (Fin (n+2)) // FirstOnly p ∧ p.cycleType = {n+2}} = 1 := by
  classical
  let a := Fin.last (n+1)
  have ha : 0 < a := by change 0 < n+1; omega
  let p : {p : Perm (Fin (n+2)) // FirstOnly p ∧ p.cycleType = {n+2}} :=
    ⟨front a,front_first ha,front_last_cycleType n⟩
  let : Unique {p : Perm (Fin (n+2)) // FirstOnly p ∧ p.cycleType = {n+2}} :=
    ⟨⟨p⟩,fun q => Subtype.ext (first_cycle_unique q.property.1 q.property.2)⟩
  exact Nat.card_unique

theorem sharp_lower_family (n : ℕ) :
    (((n : ℚ)+2) *
      (Nat.card {p : Perm (Fin (n+2)) // FirstOnly p ∧ p.cycleType = {n+2}} : ℚ)) /
      (Nat.card {p : Perm (Fin (n+2)) // FirstOnly p} : ℚ) - 1 = 1/((n : ℚ)+1) := by
  rw [first_cycle_count,first_only_count]
  push_cast
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

#print axioms first_only_count
#print axioms first_cycle_count
#print axioms sharp_lower_family

end KiwiLean.Wave50_8Lower
