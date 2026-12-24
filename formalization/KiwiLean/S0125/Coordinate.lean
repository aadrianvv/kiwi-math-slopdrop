module

public import KiwiLean.S0125.Design
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace KiwiLean.S0125

open scoped BigOperators

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

def replication (blocks : Finset (Finset V)) (v : V) : ℕ :=
  (blocks.filter fun C ↦ v ∈ C).card

def pairReplication (blocks : Finset (Finset V)) (v w : V) : ℕ :=
  (blocks.filter fun C ↦ v ∈ C ∧ w ∈ C).card

def coordinateFlow (k r l : ℕ) (B C : Finset V) : ℚ :=
  (if C = B then 1 else 0) - ((B ∩ C).card : ℚ) / ((r : ℚ) - l) +
    (k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l))

omit [Fintype V] in
lemma sum_ite_replication (blocks : Finset (Finset V)) (v : V) :
    (∑ C ∈ blocks, if v ∈ C then (1 : ℚ) else 0) = replication blocks v := by
  classical
  rw [Finset.sum_ite]
  simp [replication, nsmul_eq_mul]

omit [Fintype V] in
lemma sum_card_inter_eq_sum_pairReplication (blocks : Finset (Finset V))
    (B : Finset V) (v : V) :
    (∑ C ∈ blocks, if v ∈ C then (B ∩ C).card else 0) =
      ∑ w ∈ B, (if w = v then replication blocks v else pairReplication blocks v w) := by
  classical
  have hpoint (C : Finset V) :
      (if v ∈ C then (B ∩ C).card else 0) =
        ∑ w ∈ B, if v ∈ C ∧ w ∈ C then 1 else 0 := by
    by_cases hv : v ∈ C
    · rw [ite_eq_left hv]
      simp_rw [hv, true_and]
      rw [Finset.sum_boole]
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
    · simp [hv]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w = v
  · subst w
    simp [replication, Finset.sum_boole, and_self]
  · simp [hw, pairReplication, Finset.sum_boole]

omit [Fintype V] in
lemma sum_card_inter_eval (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k)
    (hrepl : ∀ v, replication blocks v = r)
    (hpair : ∀ v w, v ≠ w → pairReplication blocks v w = l)
    {B : Finset V} (hB : B ∈ blocks) (v : V) :
    (∑ C ∈ blocks, if v ∈ C then (B ∩ C).card else 0) =
      if v ∈ B then r + (k - 1) * l else k * l := by
  classical
  rw [sum_card_inter_eq_sum_pairReplication]
  by_cases hv : v ∈ B
  · rw [ite_eq_left hv, ← Finset.add_sum_erase B _ hv]
    have hhead : (if v = v then replication blocks v else pairReplication blocks v v) =
        replication blocks v := by simp
    rw [hhead]
    have htail : ∑ w ∈ B.erase v,
        (if w = v then replication blocks v else pairReplication blocks v w) =
        ∑ _w ∈ B.erase v, l := by
      apply Finset.sum_congr rfl
      intro w hw
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      simp [hwv, hpair v w (Ne.symm hwv)]
    rw [htail, hrepl, Finset.sum_const, Finset.card_erase_of_mem hv, hblock B hB]
    rfl
  · rw [ite_eq_right hv]
    have hzero : ∑ w ∈ B,
        (if w = v then replication blocks v else pairReplication blocks v w) =
        ∑ _w ∈ B, l := by
      apply Finset.sum_congr rfl
      intro w hw
      have hwv : w ≠ v := by
        intro h
        subst w
        exact hv hw
      simp [hwv, hpair v w (Ne.symm hwv)]
    rw [hzero, Finset.sum_const, hblock B hB]
    rfl

omit [Fintype V] in
lemma sum_card_inter_eval_cast (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k)
    (hrepl : ∀ v, replication blocks v = r)
    (hpair : ∀ v w, v ≠ w → pairReplication blocks v w = l)
    {B : Finset V} (hB : B ∈ blocks) (v : V) :
    (∑ C ∈ blocks, if v ∈ C then ((B ∩ C).card : ℚ) else 0) =
      if v ∈ B then (r : ℚ) + ((k : ℚ) - 1) * l else (k : ℚ) * l := by
  classical
  have h := sum_card_inter_eval blocks hblock hrepl hpair hB v
  have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) h
  push_cast at hcast
  by_cases hv : v ∈ B
  · have hk : 1 ≤ k := by
      rw [← hblock B hB]
      exact Finset.card_pos.mpr ⟨v, hv⟩
    rw [ite_eq_left hv] at hcast ⊢
    rw [Nat.cast_sub hk] at hcast
    exact hcast
  · rw [ite_eq_right hv] at hcast ⊢
    exact hcast

omit [Fintype V] in
lemma coordinateFlow_incidence (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k)
    (hrepl : ∀ v, replication blocks v = r)
    (hpair : ∀ v w, v ≠ w → pairReplication blocks v w = l)
    (hrpos : 0 < r) (hrl : r ≠ l)
    {B : Finset V} (hB : B ∈ blocks) (v : V) :
    incidenceMap blocks (fun C : BlockSubtype blocks ↦ coordinateFlow k r l B C.1) v = 0 := by
  classical
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrpos)
  have hrlQ : (r : ℚ) - (l : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hrl
  have hInc : incidenceMap blocks (fun C : BlockSubtype blocks ↦ coordinateFlow k r l B C.1) v =
      (∑ C ∈ blocks, if v ∈ C then coordinateFlow k r l B C else 0) := by
    rw [incidenceMap_apply]
    apply Finset.sum_congr rfl
    intro C hC
    simp [hC]
  rw [hInc]
  have hpoint (C : Finset V) :
      (if v ∈ C then coordinateFlow k r l B C else 0) =
        (if v ∈ C then (if C = B then (1 : ℚ) else 0) else 0) -
        (if v ∈ C then ((B ∩ C).card : ℚ) / ((r : ℚ) - l) else 0) +
        (if v ∈ C then (k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l)) else 0) := by
    unfold coordinateFlow
    split_ifs <;> ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hindicator : ∑ C ∈ blocks,
      (if v ∈ C then (if C = B then (1 : ℚ) else 0) else 0) =
      if v ∈ B then 1 else 0 := by
    by_cases hv : v ∈ B
    · rw [ite_eq_left hv]
      refine (Finset.sum_eq_single B ?_ ?_).trans ?_
      · intro C _ hCB
        simp [hCB]
      · intro h
        exact (h hB).elim
      · simp [hv]
    · rw [ite_eq_right hv]
      apply Finset.sum_eq_zero
      intro C _
      by_cases hCB : C = B
      · subst C
        simp [hv]
      · simp [hCB]
  have hconstant : ∑ C ∈ blocks,
      (if v ∈ C then (k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l)) else 0) =
      ((k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l))) * r := by
    calc
      ∑ C ∈ blocks, (if v ∈ C then (k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l)) else 0) =
          ((k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l))) *
            ∑ C ∈ blocks, if v ∈ C then (1 : ℚ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro C _
        split_ifs <;> ring
      _ = ((k : ℚ) * (l : ℚ) / ((r : ℚ) * ((r : ℚ) - l))) * r := by
        rw [sum_ite_replication, hrepl]
  have hinter : ∑ C ∈ blocks,
      (if v ∈ C then ((B ∩ C).card : ℚ) / ((r : ℚ) - l) else 0) =
      (∑ C ∈ blocks, if v ∈ C then ((B ∩ C).card : ℚ) else 0) / ((r : ℚ) - l) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro C _
    split_ifs <;> simp
  rw [hindicator, hconstant, hinter, sum_card_inter_eval_cast blocks hblock hrepl hpair hB]
  by_cases hv : v ∈ B <;> simp only [hv, ite_true, ite_false] <;>
    field_simp [hrQ, hrlQ] <;> ring

omit [Fintype V] in
lemma coordinateFlow_self (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k) (hrpos : 0 < r) (hrl : r ≠ l)
    {B : Finset V} (hB : B ∈ blocks) :
    coordinateFlow k r l B B = 1 - (k : ℚ) / r := by
  classical
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrpos)
  have hrlQ : (r : ℚ) - (l : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hrl
  unfold coordinateFlow
  rw [ite_eq_left rfl, Finset.inter_self, hblock B hB]
  field_simp [hrQ, hrlQ]
  ring

omit [Fintype V] in
lemma coordinateFlow_self_ne_zero (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k) (hrpos : 0 < r) (hrl : r ≠ l) (hkr : k < r)
    {B : Finset V} (hB : B ∈ blocks) : coordinateFlow k r l B B ≠ 0 := by
  rw [coordinateFlow_self blocks hblock hrpos hrl hB]
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hkrQ : (k : ℚ) < r := by exact_mod_cast hkr
  have hdiv : (k : ℚ) / r < 1 := (div_lt_one₀ hrQ).mpr hkrQ
  linarith

omit [Fintype V] in
lemma exists_coordinate_kernel_flow (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k)
    (hrepl : ∀ v, replication blocks v = r)
    (hpair : ∀ v w, v ≠ w → pairReplication blocks v w = l)
    (hrpos : 0 < r) (hrl : r ≠ l) (hkr : k < r)
    {B : Finset V} (hB : B ∈ blocks) :
    ∃ f : BlockSubtype blocks → ℚ, incidenceMap blocks f = 0 ∧ f ⟨B, hB⟩ ≠ 0 := by
  refine ⟨fun C ↦ coordinateFlow k r l B C.1, ?_, coordinateFlow_self_ne_zero blocks hblock hrpos hrl hkr hB⟩
  funext v
  exact coordinateFlow_incidence blocks hblock hrepl hpair hrpos hrl hB v

lemma sum_blockCards_eq_sum_replication (blocks : Finset (Finset V)) :
    ∑ C ∈ blocks, C.card = ∑ v, replication blocks v := by
  classical
  calc
    ∑ C ∈ blocks, C.card = ∑ C ∈ blocks, ∑ v, if v ∈ C then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      exact Finset.card_eq_sum_ite (Finset.subset_univ C)
    _ = ∑ v, ∑ C ∈ blocks, if v ∈ C then 1 else 0 := Finset.sum_comm
    _ = ∑ v, replication blocks v := by
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_boole (fun C ↦ v ∈ C) blocks

lemma card_mul_blockSize_eq_card_mul_replication (blocks : Finset (Finset V)) {k r : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k) (hrepl : ∀ v, replication blocks v = r) :
    blocks.card * k = Fintype.card V * r := by
  classical
  calc
    blocks.card * k = ∑ _C ∈ blocks, k := by simp [Finset.sum_const]
    _ = ∑ C ∈ blocks, C.card := by
      apply Finset.sum_congr rfl
      intro C hC
      exact (hblock C hC).symm
    _ = ∑ v, replication blocks v := sum_blockCards_eq_sum_replication blocks
    _ = ∑ _v : V, r := by
      apply Finset.sum_congr rfl
      intro v _
      exact hrepl v
    _ = Fintype.card V * r := by simp [Finset.sum_const]

lemma blockSize_lt_replication_of_nonsymmetric (blocks : Finset (Finset V)) {k r : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k) (hrepl : ∀ v, replication blocks v = r)
    (hrpos : 0 < r) (hnonsym : Fintype.card V < blocks.card) : k < r := by
  have hid := card_mul_blockSize_eq_card_mul_replication blocks hblock hrepl
  by_contra! hkr
  have hlt : Fintype.card V * r < blocks.card * r :=
    Nat.mul_lt_mul_of_pos_right hnonsym hrpos
  have hle : blocks.card * r ≤ blocks.card * k := Nat.mul_le_mul_left _ hkr
  omega

lemma exists_nowhereZero_integralFlow_of_nonsymmetric_design
    (blocks : Finset (Finset V)) {k r l : ℕ}
    (hblock : ∀ C ∈ blocks, C.card = k)
    (hrepl : ∀ v, replication blocks v = r)
    (hpair : ∀ v w, v ≠ w → pairReplication blocks v w = l)
    (hrpos : 0 < r) (hrl : r ≠ l) (hnonsym : Fintype.card V < blocks.card) :
    ∃ g : Finset V → ℤ, ZeroSumFlow blocks g ∧ ∀ B ∈ blocks, g B ≠ 0 := by
  have hkr := blockSize_lt_replication_of_nonsymmetric blocks hblock hrepl hrpos hnonsym
  apply exists_nowhereZero_integralFlow_of_coordinate_nontrivial
  intro B
  exact exists_coordinate_kernel_flow blocks hblock hrepl hpair hrpos hrl hkr B.property

end

end KiwiLean.S0125
