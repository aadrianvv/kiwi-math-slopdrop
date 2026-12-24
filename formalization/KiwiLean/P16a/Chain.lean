module

public import KiwiLean.P16a.Support
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-! The lower-bound construction replacing each pool quadruple by a chain
of integers. A private prime at position k occurs in terms k and k+1. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime
namespace Chain

variable {m l t L n U W : ℕ} {P : Finset ℕ}
    {A : Fin m → Finset ℕ} {b : Fin m × Fin (l+2) → ℕ}
    {C : Fin m × Fin (l+3) → ℕ}

/-- The incidence conditions needed to count supported terms. -/
structure Path (n : ℕ) (A : Fin m → Finset ℕ) (b : Fin m × Fin (l+2) → ℕ)
    (C : Fin m × Fin (l+3) → ℕ) : Prop where
  bound : ∀ e, C e ∈ Icc 1 n
  incidence : ∀ i j u k, b (u,k) ∈ (C (i,j)).primeFactors ↔
    u = i ∧ (k.val = j.val ∨ k.val + 1 = j.val)
  ends : ∀ i, A i ⊆ (C (i,0)).primeFactors ∪ (C (i,Fin.last (l+2))).primeFactors

private lemma terminal {D : Finset ℕ} {p : ℕ}
    (hP : P ⊆ Nat.primesLE U) (hd : D ⊆ P) (hc : D.card = 2)
    (hp : p.Prime) (hw : p ≤ W) (hn : U^2 * W ≤ n) :
    (∏ x ∈ D, x) * p ∈ Icc 1 n ∧ ((∏ x ∈ D, x) * p).primeFactors = D ∪ {p} := by
  have hd' : ∀ x ∈ D, Nat.Prime x := fun x hx => (Nat.mem_primesLE.mp (hP (hd hx))).2
  have hpos : 0 < ∏ x ∈ D, x := prod_pos fun x hx => (hd' x hx).pos
  have hle : (∏ x ∈ D, x) ≤ U^2 :=
    (prod_le_pow_card D id U fun x hx => (Nat.mem_primesLE.mp (hP (hd hx))).1).trans_eq
      (by rw [hc])
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos hp.pos, (Nat.mul_le_mul hle hw).trans hn⟩, ?_⟩
  rw [Nat.primeFactors_mul hpos.ne' hp.ne_zero, Nat.primeFactors_prod hd', hp.primeFactors]

private lemma exists_path (hP : P ⊆ Nat.primesLE U)
    (ha : ∀ i, A i ⊆ P) (hc : ∀ i, (A i).card = 4)
    (hb : Function.Injective b) (hb' : ∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ n)
    (hw : ∀ i, b (i, 0) ≤ W ∧ b (i, Fin.last (l+1)) ≤ W)
    (hadj : ∀ i (j : Fin (l+1)), b (i,j.castSucc) * b (i,j.succ) ≤ n)
    (hn : U^2 * W ≤ n) :
    ∃ C, Path n A b C := by
  have hD (i) : ∃ D ⊆ A i, D.card = 2 :=
    exists_subset_card_eq (by rw [hc]; decide)
  choose D hsub hcard using hD
  let R (i) := A i \ D i
  have hr (i) : (R i).card = 2 := by
    unfold R
    rw [card_sdiff_of_subset (hsub i), hc, hcard]
  have hl (i) := terminal hP ((hsub i).trans (ha i)) (hcard i)
    (hb' (i, 0)).1 (hw i).1 hn
  have ht (i) := terminal hP (sdiff_subset.trans (ha i)) (hr i)
    (hb' (i, Fin.last (l+1))).1 (hw i).2 hn
  have edge (i : Fin m) (j : Fin (l+3)) : ∃ x ∈ Icc 1 n,
      (∀ u k, b (u,k) ∈ x.primeFactors ↔ u = i ∧ (k.val = j.val ∨ k.val + 1 = j.val)) ∧
      (j.val = 0 → D i ⊆ x.primeFactors) ∧ (j.val = l+2 → R i ⊆ x.primeFactors) := by
    by_cases hj : j.val = 0
    · refine ⟨_, (hl i).1, ?_, ?_, by omega⟩
      · intro u k
        have hno : b (u,k) ∉ D i := fun h => (hb' _).2.1 (ha i (hsub i h))
        rw [(hl i).2, mem_union, mem_singleton, hb.eq_iff, Prod.mk.injEq]
        simp only [hno, false_or, Fin.ext_iff, Fin.val_zero]
        omega
      · intro _
        rw [(hl i).2]
        exact subset_union_left
    by_cases hj' : j.val = l+2
    · refine ⟨_, (ht i).1, ?_, by omega, ?_⟩
      · intro u k
        have hno : b (u,k) ∉ A i \ D i := fun h => (hb' _).2.1 (ha i (mem_sdiff.mp h).1)
        rw [(ht i).2, mem_union, mem_singleton, hb.eq_iff, Prod.mk.injEq]
        simp only [hno, false_or, Fin.ext_iff, Fin.val_last]
        omega
      · intro _
        rw [(ht i).2]
        exact subset_union_left
    let a : Fin (l+2) := ⟨j.val-1, by omega⟩
    let z : Fin (l+2) := ⟨j.val, by omega⟩
    have h₁ := hb' (i,a)
    have h₂ := hb' (i,z)
    let k : Fin (l+1) := ⟨j.val-1, by omega⟩
    have hz : k.succ = z := Fin.ext (by simp only [k, z, Fin.val_succ]; omega)
    have hbound := hadj i k
    rw [hz] at hbound
    refine ⟨b (i,a) * b (i,z), mem_Icc.mpr ⟨Nat.mul_pos h₁.1.pos h₂.1.pos, hbound⟩,
      ?_, by omega, by omega⟩
    intro u k
    rw [Nat.primeFactors_mul h₁.1.ne_zero h₂.1.ne_zero, h₁.1.primeFactors, h₂.1.primeFactors,
      mem_union, mem_singleton, mem_singleton, hb.eq_iff, hb.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
    simp only [Fin.ext_iff, a, z]
    omega
  choose X hx hi hl' hr' using edge
  refine ⟨fun e => X e.1 e.2, ⟨fun e => hx _ _, hi, fun i => ?_⟩⟩
  intro p hp
  by_cases h : p ∈ D i
  · exact mem_union_left _ (hl' i 0 rfl h)
  · exact mem_union_right _ (hr' i (Fin.last _) rfl (mem_sdiff.mpr ⟨hp,h⟩))

namespace Path

variable (H : Path n A b C)
include H

lemma uses (e : Fin m × Fin (l+3)) : ∃ k, b (e.1,k) ∈ (C e).primeFactors := by
  obtain ⟨i, j⟩ := e
  exact ⟨⟨j.val-1, by omega⟩, (H.incidence ..).mpr ⟨rfl, by simp only; omega⟩⟩

private lemma not_eq {i u : Fin m} {j v : Fin (l+3)} (hlt : j.val < v.val) :
    C (i,j) ≠ C (u,v) := by
  intro he
  by_cases hj : j.val = 0
  · have h₀ : b (i,0) ∈ (C (u,v)).primeFactors := he ▸
      (H.incidence i j i 0).mpr ⟨rfl, Or.inl hj.symm⟩
    have hv := ((H.incidence ..).mp h₀).2
    rw [Fin.val_zero] at hv
    let k : Fin (l+2) := ⟨1, by omega⟩
    have h₁ : b (u,k) ∈ (C (i,j)).primeFactors := he.symm ▸
      (H.incidence u v u k).mpr ⟨rfl, Or.inl (by unfold k; simp only; omega)⟩
    have hx := ((H.incidence ..).mp h₁).2
    simp only [k] at hx
    omega
  · let k : Fin (l+2) := ⟨j.val-1, by omega⟩
    have hk : b (i,k) ∈ (C (u,v)).primeFactors := he ▸
      (H.incidence i j i k).mpr ⟨rfl, Or.inr (by unfold k; simp only; omega)⟩
    have hx := ((H.incidence ..).mp hk).2
    simp only [k] at hx
    omega

lemma inj : Function.Injective C := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  obtain ⟨k, hk⟩ := H.uses (i,j)
  rw [he] at hk
  refine Prod.ext ((H.incidence ..).mp hk).1 (Fin.ext ?_)
  exact le_antisymm (le_of_not_gt fun h => H.not_eq h he.symm)
    (le_of_not_gt fun h => H.not_eq h he)

end Path

/-- If any term of a chain is absent, assign each selected term to the
adjacent private prime in the direction of the absent term. -/
private lemma incomplete {E : Finset (Fin (l+3))} {V : Finset (Fin (l+2))}
    (miss : E ≠ univ) (inc : ∀ j ∈ E, ∀ k : Fin (l+2),
      k.val = j.val ∨ k.val + 1 = j.val → k ∈ V) :
    E.card ≤ V.card := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ E := by
    by_contra! h
    exact miss (eq_univ_of_forall h)
  let a (j : Fin (l+3)) : Fin (l+2) :=
    ⟨if j.val < r.val then j.val else j.val-1, by split <;> omega⟩
  apply card_le_card_of_injOn a
  · intro j hj
    have hne : j ≠ r := fun h => hr (h ▸ hj)
    exact inc j hj _ (by simp only [a]; split <;> omega)
  · intro i hi j hj he
    have hi' : i ≠ r := fun h => hr (h ▸ hi)
    have hj' : j ≠ r := fun h => hr (h ▸ hj)
    simp only [a, Fin.mk.injEq] at he
    split at he <;> split at he <;> omega

/-- Count supported terms by summing first over chains. -/
private lemma count_image {a : ℕ} (C : Fin m × Fin a → ℕ) (Q : Finset ℕ) :
    (supported (univ.image C) Q).card ≤
      ∑ i, #{j | (C (i,j)).primeFactors ⊆ Q} := by
  rw [supported, filter_image]
  refine card_image_le.trans_eq ?_
  rw [card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (card_filter _ _).symm

/-- Only complete chains can contribute surplus. Each such chain uses all
of its private primes and all four pool primes. -/
private lemma count_chains (H : Path n A b C) (hb : Function.Injective b)
    (ha : ∀ i, A i ⊆ P)
    (hs : ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card)
    (Q : Finset ℕ) (hQ : Q.card ≤ L * (l+2)) :
    (supported (univ.image C) Q).card ≤ (Q ∩ univ.image b).card + (Q ∩ P).card := by
  let E (i : Fin m) := univ.filter fun j => (C (i,j)).primeFactors ⊆ Q
  let B (i : Fin m) := univ.filter fun k => b (i,k) ∈ Q
  let T := univ.filter fun i => E i = univ
  have inc (i) (j) (hj : j ∈ E i) (k : Fin (l+2))
      (hk : k.val = j.val ∨ k.val+1 = j.val) : k ∈ B i :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2
      ((H.incidence i j i k).mpr ⟨rfl, hk⟩)⟩
  have full (i) (hi : E i = univ) : B i = univ := by
    refine eq_univ_of_forall fun k => inc i k.castSucc ?_ k (Or.inl rfl)
    rw [hi]
    exact mem_univ _
  have bound (i) : (E i).card ≤ (B i).card + if E i = univ then 1 else 0 := by
    by_cases hi : E i = univ
    · simp [full i hi, hi]
    · rw [ite_eq_right hi, add_zero]
      exact incomplete hi (inc i)
  have hc : ∑ i, (B i).card ≤ (Q ∩ univ.image b).card := by
    let V := univ.filter fun p => b p ∈ Q
    have hc' : V.card = ∑ i, (B i).card := by
      unfold V
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => (card_filter _ _).symm
    rw [← hc']
    refine card_le_card_of_injOn b (fun p hp => ?_) hb.injOn
    exact mem_inter.mpr ⟨(mem_filter.mp hp).2, mem_image_of_mem b (mem_univ _)⟩
  have ht : T.card ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < l+2 by omega)
    calc
      _ = ∑ _i ∈ T, (l+2) := by rw [sum_const, smul_eq_mul]
      _ = ∑ i ∈ T, (B i).card := by
        exact sum_congr rfl fun i hi => by simp [full i (mem_filter.mp hi).2]
      _ ≤ ∑ i, (B i).card := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => Nat.zero_le _
      _ ≤ Q.card := hc.trans (card_le_card inter_subset_left)
      _ ≤ _ := hQ
  have ht' : T.card ≤ (Q ∩ P).card := by
    by_cases h : (Q ∩ P).card ≤ L
    · refine le_trans (card_le_card ?_) (hs _ inter_subset_right h)
      intro i hi
      have hf : E i = univ := (mem_filter.mp hi).2
      have all (j) : (C (i,j)).primeFactors ⊆ Q :=
        (mem_filter.mp (show j ∈ E i by rw [hf]; exact mem_univ _)).2
      exact mem_filter.mpr ⟨mem_univ _,
        subset_inter ((H.ends i).trans (union_subset (all _) (all _))) (ha i)⟩
    · omega
  apply (count_image C Q).trans
  apply (sum_le_sum (s := univ) fun i _ => bound i).trans
  rw [sum_add_distrib, ← card_filter]
  exact Nat.add_le_add hc ht'

/-- The remaining primes are added as singletons. They cannot contribute
to the surplus, since no chain term uses any of them. -/
private lemma count_all (H : Path n A b C) (hb : Function.Injective b)
    (hd : Disjoint (univ.image b) P) (ha : ∀ i, A i ⊆ P)
    (hs : ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card)
    (Q : Finset ℕ) (hQ : Q.card ≤ L * (l+2)) :
    (supported (univ.image C ∪ (Nat.primesLE n \ (univ.image b ∪ P))) Q).card ≤ Q.card := by
  let R := univ.image b ∪ P
  have hc : (supported (univ.image C) Q).card ≤ (Q ∩ R).card := by
    unfold R
    rw [inter_union_distrib_left, card_union_of_disjoint
      (hd.mono inter_subset_right inter_subset_right)]
    exact count_chains H hb ha hs Q hQ
  have ho : supported (Nat.primesLE n \ R) Q ⊆ Q \ R := by
    intro p hp
    obtain ⟨hp, hq⟩ := mem_supported.mp hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    rw [(Nat.prime_of_mem_primesLE hp).primeFactors] at hq
    exact mem_sdiff.mpr ⟨hq (mem_singleton_self p), hn⟩
  rw [supported, filter_union]
  exact (card_union_le _ _).trans ((Nat.add_le_add hc (card_le_card ho)).trans_eq
    (card_inter_add_card_sdiff Q R))

private lemma outside_disjoint (H : Path n A b C) (P : Finset ℕ) :
    Disjoint (univ.image C) (Nat.primesLE n \ (univ.image b ∪ P)) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨e, _, rfl⟩ := mem_image.mp hx
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hx'
  obtain ⟨k, hk⟩ := H.uses e
  rw [(Nat.prime_of_mem_primesLE hp).primeFactors] at hk
  exact hn (mem_union_left _ (mem_image.mpr ⟨(e.1,k), mem_univ _, mem_singleton.mp hk⟩))

end Chain

open Chain in
/-- Each pool quadruple is replaced by a chain on l+2 private primes.
A support of size at most L(l+2) has nonpositive surplus. -/
theorem chain_lower_adjacent {m l t L n U W : ℕ} {P : Finset ℕ} {A : Fin m → Finset ℕ}
    {b : Fin m × Fin (l+2) → ℕ}
    (ht : 0 < t) (hm : m = P.card + t) (hP : P ⊆ Nat.primesLE U)
    (ha : ∀ i, A i ⊆ P) (hc : ∀ i, (A i).card = 4)
    (hs : ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card)
    (hb : Function.Injective b) (hb' : ∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ n)
    (hw : ∀ i, b (i, 0) ≤ W ∧ b (i, Fin.last (l+1)) ≤ W)
    (hadj : ∀ i (j : Fin (l+1)), b (i,j.castSucc) * b (i,j.succ) ≤ n)
    (hn : U^2 * W ≤ n) :
    L * (l+2) + 1 ≤ f (π n + t) n := by
  obtain ⟨C,H⟩ := exists_path hP ha hc hb hb' hw hadj hn
  let R := univ.image b ∪ P
  let X := univ.image C ∪ (Nat.primesLE n \ R)
  have hd : Disjoint (univ.image b) P := by
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact (hb' p).2.1
  have hu : U ≤ n := by
    let i : Fin m := ⟨0, by omega⟩
    have hpos := (hb' (i,0)).1.pos.trans_le (hw i).1
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) U).trans
      ((Nat.le_mul_of_pos_right _ hpos).trans hn)
  have hr : R ⊆ Nat.primesLE n := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact Nat.mem_primesLE.mpr ⟨(hb' p).2.2, (hb' p).1⟩
    · obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (hP hx)
      exact Nat.mem_primesLE.mpr ⟨hle.trans hu, hpr⟩
  have hX : X ⊆ Icc 1 n := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨e, _, rfl⟩ := mem_image.mp hx
      exact H.bound e
    · obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hx).1
      exact mem_Icc.mpr ⟨hpr.pos,hle⟩
  have hx : X.card = π n + t := by
    have hR : R.card = m * (l+2) + P.card := by
      unfold R
      rw [card_union_of_disjoint hd, card_image_of_injective _ hb, card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcount := card_sdiff_add_card_eq_card hr
    rw [Nat.primesLE_card_eq_primeCounting, hR] at hcount
    unfold R at hcount
    unfold X
    rw [card_union_of_disjoint (outside_disjoint H P), card_image_of_injective _ H.inj,
      card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_succ]
    omega
  by_contra! h
  obtain ⟨Q,hq,_,hbad⟩ := f_spec (show π n < π n + t by omega) X hX hx
  have hsmall : Q.card ≤ L * (l+2) := hq.trans_le (Nat.le_of_lt_succ h)
  exact hbad.not_ge ((count_all H hb hd ha hs Q hsmall).trans_eq hq)

/-- Primes up to the square root automatically satisfy the adjacency bound. -/
theorem chain_lower_succ {m l t L n U W : ℕ} {P : Finset ℕ} {A : Fin m → Finset ℕ}
    {b : Fin m × Fin (l+2) → ℕ}
    (ht : 0 < t) (hm : m = P.card + t) (hP : P ⊆ Nat.primesLE U)
    (ha : ∀ i, A i ⊆ P) (hc : ∀ i, (A i).card = 4)
    (hs : ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card)
    (hb : Function.Injective b) (hb' : ∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ Nat.sqrt n)
    (hw : ∀ i, b (i, 0) ≤ W ∧ b (i, Fin.last (l+1)) ≤ W)
    (hn : U^2 * W ≤ n) :
    L * (l+2) + 1 ≤ f (π n + t) n := by
  refine chain_lower_adjacent ht hm hP ha hc hs hb ?_ hw ?_ hn
  · intro p
    exact ⟨(hb' p).1, (hb' p).2.1, (hb' p).2.2.trans (Nat.sqrt_le_self n)⟩
  · intro i j
    exact (Nat.mul_le_mul (hb' _).2.2 (hb' _).2.2).trans (Nat.sqrt_le n)

/-- The chain bound in multiplicative form. -/
theorem chain_lower {m l t L n U W : ℕ} {P : Finset ℕ} {A : Fin m → Finset ℕ}
    {b : Fin m × Fin (l+2) → ℕ}
    (ht : 0 < t) (hm : m = P.card + t) (hP : P ⊆ Nat.primesLE U)
    (ha : ∀ i, A i ⊆ P) (hc : ∀ i, (A i).card = 4)
    (hs : ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card)
    (hb : Function.Injective b) (hb' : ∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ Nat.sqrt n)
    (hw : ∀ i, b (i, 0) ≤ W ∧ b (i, Fin.last (l+1)) ≤ W)
    (hn : U^2 * W ≤ n) :
    L * (l+2) ≤ f (π n + t) n :=
  (Nat.le_succ _).trans (chain_lower_succ ht hm hP ha hc hs hb hb' hw hn)

end KiwiLean.P16a
