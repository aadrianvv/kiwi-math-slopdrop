module

public import KiwiLean.Wave5_6
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.Wave5_6.General
open KiwiLean.Wave5_6
noncomputable section
variable {kLen : ℕ} {σ : Perm kLen} [NeZero kLen]

def hasGeneralPattern {σ : Perm kLen} (f : ℕ → ℕ) (start : ℕ) : Prop :=
  ∀ i j : Fin kLen, f (start+i.val) < f (start+j.val) ↔ σ i < σ j

def occurrences {n : ℕ} (p : Perm n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => i.val+kLen ≤ n ∧ hasGeneralPattern (σ:=σ) (permSeq p) i.val)

def avoidanceCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n => (occurrences (σ:=σ)) p = ∅)).card

omit [NeZero kLen] in
theorem signs_cancel (n : ℕ) :
    (∑ p : Perm n, ∑ m ∈ ((occurrences (σ:=σ)) p).powerset, (-1 : ℤ)^m.card) =
    ((avoidanceCount (σ:=σ)) n : ℤ) := by
  classical
  unfold avoidanceCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : (occurrences (σ:=σ)) p = ∅
  · simp [h]
  · have hh := Finset.nonempty_iff_ne_empty.mpr h
    simpa [h] using Finset.sum_powerset_neg_one_pow_card_of_nonempty hh


def takeOverlaps (endBefore : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | i :: is =>
    if i < endBefore then
      let tail := takeOverlaps (i+kLen) is
      (i :: tail.1,tail.2)
    else ([],i::is)

omit [NeZero kLen] in
theorem takeOverlaps_partition (r : ℕ) (starts : List ℕ) :
    ((takeOverlaps (kLen:=kLen)) r starts).1 ++ ((takeOverlaps (kLen:=kLen)) r starts).2 = starts := by
  induction starts generalizing r with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i < r <;> simp [takeOverlaps,h,ih]

omit [NeZero kLen] in
theorem takeOverlaps_chain (r : ℕ) (starts : List ℕ) :
    (r :: (((takeOverlaps (kLen:=kLen)) r starts).1.map (·+kLen))).IsChain
      (fun a b => b < a+kLen) := by
  induction starts generalizing r with
  | nil => simp [takeOverlaps]
  | cons i is ih =>
    by_cases h : i < r <;> simp [takeOverlaps,h,List.isChain_cons_cons,ih]

def endOf (r : ℕ) (starts : List ℕ) : ℕ := starts.foldl (fun _ x => x+kLen) r

omit [NeZero kLen] in
theorem takeOverlaps_next (r : ℕ) (starts : List ℕ) :
    ∀ x ∈ ((takeOverlaps (kLen:=kLen)) r starts).2.head?,
      (endOf (kLen:=kLen)) r ((takeOverlaps (kLen:=kLen)) r starts).1 ≤ x := by
  induction starts generalizing r with
  | nil => simp [takeOverlaps]
  | cons i is ih =>
    by_cases h : i < r
    · simpa [takeOverlaps,h,endOf] using ih (i+kLen)
    · simp [takeOverlaps,h,endOf,le_of_not_gt h]


omit [NeZero kLen] in
theorem takeOverlaps_unique (r : ℕ) (a b : List ℕ)
    (ha : (r :: a.map (·+kLen)).IsChain (fun x y => y < x+kLen))
    (hb : ∀ i ∈ b.head?, (endOf (kLen:=kLen)) r a ≤ i) :
    (takeOverlaps (kLen:=kLen)) r (a++b) = (a,b) := by
  induction a generalizing r with
  | nil =>
    cases b with
    | nil => rfl
    | cons i is =>
      have hh := hb i (by simp)
      have hi : ¬ i < r := not_lt.mpr hh
      simp [takeOverlaps,hi]
  | cons i is ih =>
    have hch : ((i+kLen) :: is.map (·+kLen)).IsChain (fun x y => y < x+kLen) := by
      exact (List.isChain_cons_cons.mp ha).2
    have hi : i < r := by
      have hh := (List.isChain_cons_cons.mp ha).1
      change i+kLen < r+kLen at hh
      omega
    have hb' : ∀ j ∈ b.head?, (endOf (kLen:=kLen)) (i+kLen) is ≤ j := hb
    simp [takeOverlaps,hi,ih _ hch hb']



abbrev ValueBlock (m n : ℕ) := {s : Finset (Fin (m+n)) // s.card = m}

def leftValues {m n : ℕ} (S : ValueBlock m n) : Fin m ≃o S.val :=
  S.val.orderIsoOfFin S.property

def rightValues {m n : ℕ} (S : ValueBlock m n) : Fin n ≃o (S.valᶜ : Finset (Fin (m+n))) :=
  (S.valᶜ : Finset _).orderIsoOfFin (by rw [Finset.card_compl,Fintype.card_fin,S.property]; omega)

def valuesJoin {m n : ℕ} (S : ValueBlock m n) : Fin m ⊕ Fin n ≃ Fin (m+n) :=
  ((leftValues S).toEquiv.sumCongr
    ((rightValues S).toEquiv.trans
      (Set.equivOfEq (Finset.coe_compl S.val)))).trans (Equiv.sumCompl (fun x => x ∈ S.val))

def blockJoin {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n) : Perm (m+n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p q)).trans (valuesJoin S)

theorem blockJoin_left {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n) (i : Fin m) :
    blockJoin S p q (finSumFinEquiv (Sum.inl i)) = ((leftValues S) (p i)).val := by
  simp [blockJoin,valuesJoin]
  rfl

theorem blockJoin_right {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n) (i : Fin n) :
    blockJoin S p q (finSumFinEquiv (Sum.inr i)) = ((rightValues S) (q i)).val := by
  simp [blockJoin,valuesJoin,Set.equivOfEq]
  rfl

theorem blockJoin_left_order {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n) (i j : Fin m) :
    blockJoin S p q (finSumFinEquiv (Sum.inl i)) < blockJoin S p q (finSumFinEquiv (Sum.inl j)) ↔ p i < p j := by
  rw [blockJoin_left,blockJoin_left]
  exact (leftValues S).lt_iff_lt

theorem blockJoin_right_order {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n) (i j : Fin n) :
    blockJoin S p q (finSumFinEquiv (Sum.inr i)) < blockJoin S p q (finSumFinEquiv (Sum.inr j)) ↔ q i < q j := by
  rw [blockJoin_right,blockJoin_right]
  exact (rightValues S).lt_iff_lt


def prefixEmbedding (m n : ℕ) (p : Perm (m+n)) : Fin m ↪ Fin (m+n) :=
  ⟨fun i => p (finSumFinEquiv (.inl i)),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective (p.injective h))⟩

def suffixEmbedding (m n : ℕ) (p : Perm (m+n)) : Fin n ↪ Fin (m+n) :=
  ⟨fun i => p (finSumFinEquiv (.inr i)),fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective (p.injective h))⟩

def prefixBlock (m n : ℕ) (p : Perm (m+n)) : ValueBlock m n :=
  ⟨Finset.univ.map (prefixEmbedding m n p), by simp⟩

theorem suffixBlock (m n : ℕ) (p : Perm (m+n)) :
    Finset.univ.map (suffixEmbedding m n p) = (prefixBlock m n p).valᶜ := by
  ext x
  simp only [prefixBlock,Finset.mem_compl,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · intro hm hn
    obtain ⟨j,hj⟩ := hm
    obtain ⟨i,hi⟩ := hn
    have hh := p.injective ((show p (finSumFinEquiv (Sum.inl i)) = x from hi).trans
      (show p (finSumFinEquiv (Sum.inr j)) = x from hj).symm)
    have hh' : (Sum.inl i : Fin m ⊕ Fin n) = Sum.inr j := finSumFinEquiv.injective hh
    cases hh'
  · intro hx
    have ha : p (finSumFinEquiv (finSumFinEquiv.symm (p.symm x))) = x := by simp
    cases ha' : finSumFinEquiv.symm (p.symm x) with
    | inl i =>
      rw [ha'] at ha
      exact (hx ⟨i,ha⟩).elim
    | inr j =>
      rw [ha'] at ha
      exact ⟨j,ha⟩

def prefixStd (m n : ℕ) (p : Perm (m+n)) : Perm m := by
  let f (i : Fin m) : (prefixBlock m n p).val :=
    ⟨prefixEmbedding m n p i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let e : Fin m ≃ (prefixBlock m n p).val := Equiv.ofBijective f ⟨?_,?_⟩
  · exact e.trans (leftValues _).symm.toEquiv
  · intro i j h
    exact (prefixEmbedding m n p).injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.property
    exact ⟨i,Subtype.ext hi⟩

def suffixStd (m n : ℕ) (p : Perm (m+n)) : Perm n := by
  let f (i : Fin n) : ((prefixBlock m n p).valᶜ : Finset (Fin (m+n))) :=
    ⟨suffixEmbedding m n p i,by
      rw [← suffixBlock m n p]
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let e : Fin n ≃ ((prefixBlock m n p).valᶜ : Finset (Fin (m+n))) := Equiv.ofBijective f ⟨?_,?_⟩
  · exact e.trans (rightValues _).symm.toEquiv
  · intro i j h
    exact (suffixEmbedding m n p).injective (congrArg Subtype.val h)
  · intro x
    have hx : (x.val : Fin (m+n)) ∈ Finset.univ.map (suffixEmbedding m n p) := by
      rw [suffixBlock m n p]
      exact x.property
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact ⟨i,Subtype.ext hi⟩

theorem blockJoin_std (m n : ℕ) (p : Perm (m+n)) :
    blockJoin (prefixBlock m n p) (prefixStd m n p) (suffixStd m n p) = p := by
  ext x
  obtain ⟨u,rfl⟩ := (@finSumFinEquiv m n).surjective x
  cases u with
  | inl i =>
    rw [blockJoin_left]
    simp [prefixStd,prefixEmbedding]
  | inr i =>
    rw [blockJoin_right]
    simp [suffixStd,suffixEmbedding]


theorem valueBlock_card (m n : ℕ) : Fintype.card (ValueBlock m n) = (m+n).choose m := by
  rw [← Nat.card_eq_fintype_card]
  exact (Set.powersetCard.card (α := Fin (m+n)) (n := m)).trans (by simp)

def blockEquiv (m n : ℕ) : ValueBlock m n × Perm m × Perm n ≃ Perm (m+n) :=
  Equiv.ofBijective (fun q => blockJoin q.1 q.2.1 q.2.2) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro p
      exact ⟨(prefixBlock m n p,prefixStd m n p,suffixStd m n p),blockJoin_std m n p⟩
    · rw [Fintype.card_prod,Fintype.card_prod,valueBlock_card,Fintype.card_perm,Fintype.card_perm,
        Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc]
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n))

theorem block_sum_product (m n : ℕ) (u : Perm m → ℤ) (v : Perm n → ℤ) :
    (∑ x : ValueBlock m n × Perm m × Perm n, u x.2.1 * v x.2.2) =
      ((m+n).choose m : ℤ)*(∑ x, u x)*(∑ y, v y) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,valueBlock_card]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  ring


omit [NeZero kLen] in
theorem pattern_in_left {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n)
    (s : ℕ) (hs : s+kLen ≤ m) :
    hasGeneralPattern (σ:=σ) (permSeq (blockJoin S p q)) s ↔ hasGeneralPattern (σ:=σ) (permSeq p) s := by
  have ht (i j : Fin kLen) :
      permSeq (blockJoin S p q) (s+i.val) < permSeq (blockJoin S p q) (s+j.val) ↔
        permSeq p (s+i.val) < permSeq p (s+j.val) := by
    have hi : s+i.val < m := by omega
    have hj : s+j.val < m := by omega
    have hi' : s+i.val < m+n := by omega
    have hj' : s+j.val < m+n := by omega
    simpa [permSeq,hi,hj,hi',hj',finSumFinEquiv_apply_left] using
      blockJoin_left_order S p q ⟨_,hi⟩ ⟨_,hj⟩
  unfold hasGeneralPattern
  simp only [ht]

omit [NeZero kLen] in
theorem pattern_in_right {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n)
    (s : ℕ) (hs : s+kLen ≤ n) :
    hasGeneralPattern (σ:=σ) (permSeq (blockJoin S p q)) (m+s) ↔ hasGeneralPattern (σ:=σ) (permSeq q) s := by
  have ht (i j : Fin kLen) :
      permSeq (blockJoin S p q) ((m+s)+i.val) < permSeq (blockJoin S p q) ((m+s)+j.val) ↔
        permSeq q (s+i.val) < permSeq q (s+j.val) := by
    have hi : s+i.val < n := by omega
    have hj : s+j.val < n := by omega
    have hi' : m+(s+i.val) < m+n := by omega
    have hj' : m+(s+j.val) < m+n := by omega
    simpa [permSeq,hi,hj,hi',hj',Nat.add_assoc,Nat.add_comm, Nat.add_left_comm,
      finSumFinEquiv_apply_right] using
      blockJoin_right_order S p q ⟨_,hi⟩ ⟨_,hj⟩
  unfold hasGeneralPattern
  simp only [ht]



def startLeft (m n : ℕ) : Fin m ↪ Fin (m+n) :=
  ⟨fun i => finSumFinEquiv (.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

def startRight (m n : ℕ) : Fin n ↪ Fin (m+n) :=
  ⟨fun i => finSumFinEquiv (.inr i), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩

theorem startLeft_val (m n : ℕ) (i : Fin m) : (startLeft m n i).val = i.val := by
  simp [startLeft,finSumFinEquiv_apply_left]

theorem startRight_val (m n : ℕ) (i : Fin n) : (startRight m n i).val = m+i.val := by
  simp [startRight,finSumFinEquiv_apply_right]


omit [NeZero kLen] in
theorem marked_separation {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n)
    (a : Finset (Fin m)) (b : Finset (Fin n)) (ha : a ⊆ (occurrences (σ:=σ)) p) (hb : b ⊆ (occurrences (σ:=σ)) q) :
    a.map (startLeft m n) ∪ b.map (startRight m n) ⊆ (occurrences (σ:=σ)) (blockJoin S p q) := by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    have hh := Finset.mem_filter.mp (ha hj)
    have h' : j.val+kLen ≤ m ∧ hasGeneralPattern (σ:=σ) (permSeq p) j.val := hh.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [startLeft_val]
    exact ⟨by omega,((pattern_in_left (σ:=σ)) S p q _ h'.1).mpr h'.2⟩
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    have hh := Finset.mem_filter.mp (hb hj)
    have h' : j.val+kLen ≤ n ∧ hasGeneralPattern (σ:=σ) (permSeq q) j.val := hh.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [startRight_val]
    exact ⟨by omega,((pattern_in_right (σ:=σ)) S p q _ h'.1).mpr h'.2⟩

theorem marked_separation_sign (m n : ℕ) (a : Finset (Fin m)) (b : Finset (Fin n)) :
    (-1:ℤ)^((a.map (startLeft m n) ∪ b.map (startRight m n)).card) =
      (-1:ℤ)^a.card * (-1:ℤ)^b.card := by
  classical
  have hd : Disjoint (a.map (startLeft m n)) (b.map (startRight m n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h1
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h2
    have he := congrArg Fin.val (hi.trans hj.symm)
    rw [startLeft_val,startRight_val] at he
    omega
  rw [Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,pow_add]


omit [NeZero kLen] in
theorem endOf_cons (r i : ℕ) (is : List ℕ) : (endOf (kLen:=kLen)) r (i::is) = (endOf (kLen:=kLen)) (i+kLen) is := rfl

omit [NeZero kLen] in
theorem endOf_ge {r : ℕ} {a : List ℕ} (h : a.Pairwise (· < ·))
    (hr : ∀ i ∈ a, r ≤ i+kLen) : r ≤ (endOf (kLen:=kLen)) r a := by
  induction a generalizing r with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [endOf_cons]
    refine (hr i (by simp)).trans (ih (List.pairwise_cons.mp h).2 ?_)
    intro j hj
    have hh := (List.pairwise_cons.mp h).1 j hj
    omega

omit [NeZero kLen] in
theorem endOf_covers {r : ℕ} {a : List ℕ} (h : a.Pairwise (· < ·)) :
    ∀ i ∈ a, i+kLen ≤ (endOf (kLen:=kLen)) r a := by
  induction a generalizing r with
  | nil => simp
  | cons i is ih =>
    intro j hj
    rw [endOf_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · apply (endOf_ge (kLen:=kLen)) (List.pairwise_cons.mp h).2
      intro k hk
      have hh := (List.pairwise_cons.mp h).1 k hk
      omega
    · exact ih (List.pairwise_cons.mp h).2 j hj

omit [NeZero kLen] in
theorem takeOverlaps_cut_valid (r : ℕ) {starts : List ℕ} (hs : starts.Pairwise (· < ·)) :
    (∀ i ∈ ((takeOverlaps (kLen:=kLen)) r starts).1, i+kLen ≤ (endOf (kLen:=kLen)) r ((takeOverlaps (kLen:=kLen)) r starts).1) ∧
    (∀ j ∈ ((takeOverlaps (kLen:=kLen)) r starts).2, (endOf (kLen:=kLen)) r ((takeOverlaps (kLen:=kLen)) r starts).1 ≤ j) := by
  let a := ((takeOverlaps (kLen:=kLen)) r starts).1
  let b := ((takeOverlaps (kLen:=kLen)) r starts).2
  have he : a++b = starts := (takeOverlaps_partition (kLen:=kLen)) r starts
  rw [← he,List.pairwise_append] at hs
  refine ⟨(endOf_covers (kLen:=kLen)) hs.1,?_⟩
  intro j hj
  change j ∈ b at hj
  change (endOf (kLen:=kLen)) r a ≤ j
  cases hB : b with
  | nil => simp [hB] at hj
  | cons x xs =>
    have hfirst : (endOf (kLen:=kLen)) r a ≤ x := (takeOverlaps_next (kLen:=kLen)) r starts x (by change x ∈ b.head?; simp [hB])
    rw [hB] at hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hfirst
    · have hp : (x::xs).Pairwise (· < ·) := hB ▸ hs.2.1
      exact hfirst.trans ((List.pairwise_cons.mp hp).1 _ hj').le


omit [NeZero kLen] in
theorem endOf_le {r n : ℕ} (a : List ℕ) (hr : r ≤ n) (ha : ∀ i ∈ a, i+kLen ≤ n) :
    (endOf (kLen:=kLen)) r a ≤ n := by
  induction a generalizing r with
  | nil => exact hr
  | cons i is ih =>
    rw [endOf_cons]
    exact ih (ha i (by simp)) (fun j hj => ha j (by simp [hj]))

theorem chain_first_component {n : ℕ} (starts : List ℕ)
    (hs : starts.Pairwise (· < ·)) (hN : 0 < n) (hb : ∀ i ∈ starts, i+kLen ≤ n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ a b : List ℕ,
      a++b = starts ∧
      (∀ i ∈ a, i+kLen ≤ k) ∧ (∀ j ∈ b, k ≤ j) ∧
      ((k = 1 ∧ a = []) ∨
        (∃ tail, a = 0::tail ∧ (endOf (kLen:=kLen)) kLen tail = k ∧
          (kLen :: tail.map (·+kLen)).IsChain (fun x y => y < x+kLen))) := by
  cases starts with
  | nil => exact ⟨1,by omega,hN,[],[],rfl,by simp,by simp,Or.inl ⟨rfl,rfl⟩⟩
  | cons i is =>
    by_cases h : i = 0
    · subst i
      let a := ((takeOverlaps (kLen:=kLen)) kLen is).1
      let b := ((takeOverlaps (kLen:=kLen)) kLen is).2
      let k := (endOf (kLen:=kLen)) kLen a
      have hjoin : a++b = is := (takeOverlaps_partition (kLen:=kLen)) kLen is
      have hsp := (List.pairwise_cons.mp hs).2
      have hcut := (takeOverlaps_cut_valid (kLen:=kLen)) kLen hsp
      have ha (j) (hj : j ∈ a) : j ∈ is := by rw [← hjoin]; exact List.mem_append_left _ hj
      have hkLen : kLen ≤ n := by have hh := hb 0 (by simp); omega
      have hn : k ≤ n := (endOf_le (kLen:=kLen)) a hkLen (fun j hj => hb j (by simp [ha j hj]))
      have hkLenk : kLen ≤ k := by
        apply (endOf_ge (kLen:=kLen))
        · rw [← hjoin,List.pairwise_append] at hsp
          exact hsp.1
        · intro j _
          omega
      have hpos := NeZero.pos kLen
      refine ⟨k,by omega,hn,0::a,b,by simp [hjoin],?_,hcut.2,
        Or.inr ⟨a,rfl,rfl,(takeOverlaps_chain (kLen:=kLen)) kLen is⟩⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · omega
      · exact hcut.1 j hj'
    · refine ⟨1,by omega,hN,[],i::is,rfl,by simp,?_,Or.inl ⟨rfl,rfl⟩⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have ht := (List.pairwise_cons.mp hs).1 _ hj
        omega


def FirstComponent (starts : List ℕ) (k : ℕ) (a b : List ℕ) : Prop :=
  a++b = starts ∧
  (∀ i ∈ a, i+kLen ≤ k) ∧ (∀ j ∈ b, k ≤ j) ∧
  ((k = 1 ∧ a = []) ∨ (∃ t, a = 0::t ∧ (endOf (kLen:=kLen)) kLen t = k ∧
    (kLen :: t.map (·+kLen)).IsChain (fun x y => y < x+kLen)))

omit [NeZero kLen] in
theorem first_component_unique {s a b a' b' : List ℕ} {k k' : ℕ}
    (h : (FirstComponent (kLen:=kLen)) s k a b) (h' : (FirstComponent (kLen:=kLen)) s k' a' b') :
    k = k' ∧ a = a' ∧ b = b' := by
  obtain ⟨hjoin,_,hB,hA⟩ := h
  obtain ⟨hjoin',_,hB',hA'⟩ := h'
  rcases hA with ⟨rfl,rfl⟩ | ⟨t,rfl,ht,htc⟩ <;>
    rcases hA' with ⟨rfl,rfl⟩ | ⟨t',rfl,ht',htc'⟩
  · exact ⟨rfl,rfl,hjoin.trans hjoin'.symm⟩
  · exfalso
    have hh : 0 ∈ b := by rw [show b = s from hjoin, ← hjoin']; simp
    have := hB 0 hh
    omega
  · exfalso
    have hh : 0 ∈ b' := by rw [show b' = s from hjoin', ← hjoin]; simp
    have := hB' 0 hh
    omega
  · have hb : ∀ i ∈ b.head?, (endOf (kLen:=kLen)) kLen t ≤ i := by
      intro i hi
      rw [ht]
      exact hB i (List.mem_of_mem_head? hi)
    have hb' : ∀ i ∈ b'.head?, (endOf (kLen:=kLen)) kLen t' ≤ i := by
      intro i hi
      rw [ht']
      exact hB' i (List.mem_of_mem_head? hi)
    have hsplit : t++b = t'++b' := by
      have hh := hjoin.trans hjoin'.symm
      exact (List.cons.inj hh).2
    have hta := (takeOverlaps_unique (kLen:=kLen)) kLen t b htc hb
    have hta' := (takeOverlaps_unique (kLen:=kLen)) kLen t' b' htc' hb'
    rw [hsplit,hta'] at hta
    obtain ⟨h1,h2⟩ := Prod.mk.inj hta
    exact ⟨ht.symm.trans (h1.symm ▸ ht'),congrArg (List.cons 0) h1.symm,h2.symm⟩


def startsOf {n : ℕ} (a : Finset (Fin n)) : List ℕ := (a.image Fin.val).sort

theorem startsOf_strict {n : ℕ} (a : Finset (Fin n)) : (startsOf a).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

theorem mem_startsOf {n i : ℕ} {a : Finset (Fin n)} :
    i ∈ startsOf a ↔ ∃ x ∈ a, x.val = i := by
  simp [startsOf]

def liftStarts (n : ℕ) (s : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ s)

theorem lift_startsOf {n : ℕ} (a : Finset (Fin n)) : liftStarts n (startsOf a) = a := by
  ext i
  simp only [liftStarts,Finset.mem_filter,Finset.mem_univ,true_and,mem_startsOf]
  constructor
  · rintro ⟨j,hj,hij⟩
    exact (Fin.ext hij) ▸ hj
  · exact fun h => ⟨_,h,rfl⟩

theorem starts_liftStarts (n : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·))
    (hN : ∀ i ∈ s, i < n) :
    startsOf (liftStarts n s) = s := by
  have he : (liftStarts n s).image Fin.val = s.toFinset := by
    ext x
    simp only [liftStarts,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    exact ⟨fun ⟨i,hi,he⟩ => he ▸ hi,fun h => ⟨⟨x,hN x h⟩,h,rfl⟩⟩
  rw [startsOf,he,List.toFinset_sort _ hs.nodup]
  exact hs.imp (fun h => h.le)

omit [NeZero kLen] in
theorem starts_bounded {n : ℕ} {p : Perm n} {a : Finset (Fin n)}
    (hsub : a ⊆ (occurrences (σ:=σ)) p) (i : ℕ) (hi : i ∈ startsOf a) :
    i+kLen ≤ n ∧ hasGeneralPattern (σ:=σ) (permSeq p) i := by
  classical
  obtain ⟨x,h,he⟩ := mem_startsOf.mp hi
  exact he ▸ (Finset.mem_filter.mp (hsub h)).2


theorem starts_of_join {m n : ℕ} (a : Finset (Fin m)) (b : Finset (Fin n)) :
    startsOf (a.map (startLeft m n) ∪ b.map (startRight m n)) =
      startsOf a ++ (startsOf b).map (m+·) := by
  classical
  let s := startsOf a ++ (startsOf b).map (m+·)
  have he : a.map (startLeft m n) ∪ b.map (startRight m n) = liftStarts (m+n) s := by
    ext x
    simp only [Finset.mem_union,Finset.mem_map,liftStarts,Finset.mem_filter,Finset.mem_univ,true_and,
      s,List.mem_append,List.mem_map,mem_startsOf]
    constructor
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · exact Or.inl ⟨j,hj,(startLeft_val _ _ _).symm⟩
      · exact Or.inr ⟨j.val,⟨j,hj,rfl⟩,(startRight_val _ _ _).symm⟩
    · rintro (⟨j,hj,he⟩ | ⟨v,⟨j,hj,hjv⟩,he⟩)
      · exact Or.inl ⟨j,hj,Fin.ext ((startLeft_val _ _ _).trans he)⟩
      · exact Or.inr ⟨j,hj,Fin.ext ((startRight_val _ _ _).trans (hjv ▸ he))⟩
  rw [he,starts_liftStarts]
  · dsimp only [s]
    rw [List.pairwise_append]
    refine ⟨startsOf_strict a, List.pairwise_map.mpr ((startsOf_strict b).imp (fun h => by omega)),?_⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_startsOf.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i,hi,rfl⟩ := mem_startsOf.mp hx
      omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_startsOf.mp hv
      omega


def prefixShape {m : ℕ} (a : Finset (Fin m)) : Prop :=
  (m = 1 ∧ a = ∅) ∨ ∃ t,
    startsOf a = 0::t ∧ (endOf (kLen:=kLen)) kLen t = m ∧
      (kLen :: t.map (·+kLen)).IsChain (fun x y => y < x+kLen)

omit [NeZero kLen] in
theorem first_component_of_join {m n : ℕ} (p : Perm m)
    (a : Finset (Fin m)) (b : Finset (Fin n))
    (ha : a ⊆ (occurrences (σ:=σ)) p) (hshape : (prefixShape (kLen:=kLen)) a) :
    (FirstComponent (kLen:=kLen)) (startsOf (a.map (startLeft m n) ∪ b.map (startRight m n)))
      m (startsOf a) ((startsOf b).map (m+·)) := by
  refine ⟨(starts_of_join a b).symm,fun i hi => ((starts_bounded (σ:=σ)) ha i hi).1,?_,?_⟩
  · intro j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    omega
  · rcases hshape with ⟨hm,rfl⟩ | h
    · exact Or.inl ⟨hm,by simp [startsOf]⟩
    · exact Or.inr h



theorem extract_component {m n : ℕ} (S : ValueBlock m n) (p : Perm m) (q : Perm n)
    (c : Finset (Fin (m+n))) (hc : c ⊆ (occurrences (σ:=σ)) (blockJoin S p q))
    (a b : List ℕ) (h : (FirstComponent (kLen:=kLen)) (startsOf c) m a b) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
      A ⊆ (occurrences (σ:=σ)) p ∧ B ⊆ (occurrences (σ:=σ)) q ∧ (prefixShape (kLen:=kLen)) A ∧
      A.map (startLeft m n) ∪ B.map (startRight m n) = c := by
  classical
  obtain ⟨hjoin,hA,hB,hshape⟩ := h
  have ha (i : ℕ) (hi : i ∈ a) : i ∈ startsOf c := by
    rw [← hjoin]; exact List.mem_append_left _ hi
  have hb (i : ℕ) (hi : i ∈ b) : i ∈ startsOf c := by
    rw [← hjoin]; exact List.mem_append_right _ hi
  have hd := startsOf_strict c
  rw [← hjoin,List.pairwise_append] at hd
  let A := liftStarts m a
  let B := liftStarts n (b.map (·-m))
  have hpos := NeZero.pos kLen
  have hAst : startsOf A = a := starts_liftStarts m a hd.1 (fun i hi => by have := hA i hi; omega)
  have hBst : startsOf B = b.map (·-m) := by
    refine starts_liftStarts n _ (List.pairwise_map.mpr ?_) ?_
    · apply hd.2.1.imp_of_mem
      intro i j hi hj hij
      have := hB i hi
      have := hB j hj
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := ((starts_bounded (σ:=σ)) hc j (hb j hj)).1
      have := hB j hj
      omega
  have hSB : (b.map (·-m)).map (m+·) = b := by
    rw [List.map_map]
    calc
      b.map ((m+·) ∘ (·-m)) = b.map id := by
        apply List.map_congr_left
        intro j hj
        have := hB j hj
        change m + (j-m) = j; omega
      _ = b := List.map_id _
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro i hi
    have ha' : i.val ∈ a := hAst ▸ mem_startsOf.mpr ⟨i,hi,rfl⟩
    have hpat := ((starts_bounded (σ:=σ)) hc i.val (ha _ ha')).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA _ ha', ((pattern_in_left (σ:=σ)) S p q _ (hA _ ha')).mp hpat⟩
  · intro i hi
    have hb' : i.val ∈ b.map (·-m) := hBst ▸ mem_startsOf.mpr ⟨i,hi,rfl⟩
    obtain ⟨j,hj,hij⟩ := List.mem_map.mp hb'
    obtain ⟨hlen,hpat⟩ := (starts_bounded (σ:=σ)) hc j (hb _ hj)
    have he : m+i.val = j := by have := hB j hj; omega
    have hf : i.val+kLen ≤ n := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,((pattern_in_right (σ:=σ)) S p q _ hf).mp (he.symm ▸ hpat)⟩
  · rcases hshape with ⟨hm,he⟩ | ⟨t,he,hend,hchain⟩
    · left
      refine ⟨hm,?_⟩
      simp [A,he,liftStarts]
    · exact Or.inr ⟨t,hAst.trans he,hend,hchain⟩
  · rw [← lift_startsOf (A.map (startLeft m n) ∪ B.map (startRight m n)),
      starts_of_join,hAst,hBst,hSB,hjoin,lift_startsOf]



theorem same_join_marks {m n : ℕ} {A A' : Finset (Fin m)} {B B' : Finset (Fin n)}
    (h : A.map (startLeft m n) ∪ B.map (startRight m n) =
      A'.map (startLeft m n) ∪ B'.map (startRight m n)) :
    A = A' ∧ B = B' := by
  classical
  have left (X Y : Finset (Fin m)) (U V : Finset (Fin n))
      (he : X.map (startLeft m n) ∪ U.map (startRight m n) =
        Y.map (startLeft m n) ∪ V.map (startRight m n)) : X ⊆ Y := by
    intro i hi
    have hmem := Finset.mem_union_left (U.map (startRight m n)) (Finset.mem_map.mpr ⟨i,hi,rfl⟩ :
      startLeft m n i ∈ X.map (startLeft m n))
    rw [he] at hmem
    rcases Finset.mem_union.mp hmem with hl | hr
    · obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hl
      exact ((startLeft m n).injective eq) ▸ hj
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hr
      have t := congrArg Fin.val eq
      rw [startLeft_val,startRight_val] at t
      omega
  have right (X Y : Finset (Fin m)) (U V : Finset (Fin n))
      (he : X.map (startLeft m n) ∪ U.map (startRight m n) =
        Y.map (startLeft m n) ∪ V.map (startRight m n)) : U ⊆ V := by
    intro i hi
    have hmem := Finset.mem_union_right (X.map (startLeft m n)) (Finset.mem_map.mpr ⟨i,hi,rfl⟩ :
      startRight m n i ∈ U.map (startRight m n))
    rw [he] at hmem
    rcases Finset.mem_union.mp hmem with hl | hr
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hl
      have t := congrArg Fin.val eq
      rw [startLeft_val,startRight_val] at t
      omega
    · obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hr
      exact ((startRight m n).injective eq) ▸ hj
  exact ⟨Finset.Subset.antisymm (left A A' B B' h) (left A' A B' B h.symm),
    Finset.Subset.antisymm (right A A' B B' h) (right A' A B' B h.symm)⟩


abbrev MarkedWord (n : ℕ) := Σ p : Perm n, {a : Finset (Fin n) // a ⊆ (occurrences (σ:=σ)) p}

abbrev PrefixWord (n : ℕ) := {x : (MarkedWord (σ:=σ)) n // (prefixShape (kLen:=kLen)) x.2.val}

def joinMarked {m n : ℕ} (S : ValueBlock m n) (a : (PrefixWord (σ:=σ)) m) (b : (MarkedWord (σ:=σ)) n) :
    (MarkedWord (σ:=σ)) (m+n) :=
  ⟨blockJoin S a.val.1 b.1,⟨a.val.2.val.map (startLeft m n) ∪ b.2.val.map (startRight m n),
    (marked_separation (σ:=σ)) S _ _ _ _ a.val.2.property b.2.property⟩⟩

omit [NeZero kLen] in
theorem joinMarked_injective (m n : ℕ) :
    Function.Injective (fun x : ValueBlock m n × (PrefixWord (σ:=σ)) m × (MarkedWord (σ:=σ)) n =>
      (joinMarked (σ:=σ)) x.1 x.2.1 x.2.2) := by
  rintro ⟨S,⟨⟨p,⟨a,ha⟩⟩,sa⟩,⟨q,⟨b,hb⟩⟩⟩
    ⟨S',⟨⟨p',⟨a',ha'⟩⟩,sa'⟩,⟨q',⟨b',hb'⟩⟩⟩ h
  have hword := congrArg Sigma.fst h
  change blockJoin S p q = blockJoin S' p' q' at hword
  have hs : (S,p,q) = (S',p',q') := (blockEquiv m n).injective hword
  obtain ⟨rfl,ht⟩ := Prod.mk.inj hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  have hmarks := congrArg (fun x : (MarkedWord (σ:=σ)) (m+n) => x.2.val) h
  obtain ⟨rfl,rfl⟩ := same_join_marks hmarks
  rfl

theorem joinMarked_at_cut {m n : ℕ} (x : (MarkedWord (σ:=σ)) (m+n))
    (a b : List ℕ) (h : (FirstComponent (kLen:=kLen)) (startsOf x.2.val) m a b) :
    ∃ S : ValueBlock m n, ∃ A : (PrefixWord (σ:=σ)) m, ∃ B : (MarkedWord (σ:=σ)) n, (joinMarked (σ:=σ)) S A B = x := by
  obtain ⟨S,p,q,he⟩ : ∃ S : ValueBlock m n, ∃ p : Perm m, ∃ q : Perm n,
      blockJoin S p q = x.1 := by
    obtain ⟨⟨S,p,q⟩,he⟩ := (blockEquiv m n).surjective x.1
    exact ⟨S,p,q,he⟩
  rcases x with ⟨x,⟨c,hc⟩⟩
  change blockJoin S p q = x at he
  subst x
  obtain ⟨A,B,hA,hB,hs,hc⟩ := (extract_component (σ:=σ)) S p q c hc a b h
  refine ⟨S,⟨⟨p,⟨A,hA⟩⟩,hs⟩,⟨q,⟨B,hB⟩⟩,?_⟩
  unfold joinMarked
  refine Sigma.ext ?_ ?_
  · rfl
  · exact heq_of_eq (Subtype.ext hc)



def MarkedWord.starts {n : ℕ} (x : (MarkedWord (σ:=σ)) n) := startsOf x.2.val

omit [NeZero kLen] in
theorem starts_cast {a b : ℕ} (e : a = b) (x : (MarkedWord (σ:=σ)) a) :
    (e ▸ x : (MarkedWord (σ:=σ)) b).starts = x.starts := by
  cases e
  rfl

abbrev Cut (n : ℕ) := {m : ℕ // 0 < m ∧ m ≤ n}

abbrev SplitWord (n : ℕ) := Σ k : Cut n,
  ValueBlock k.val (n-k.val) × (PrefixWord (σ:=σ)) k.val × (MarkedWord (σ:=σ)) (n-k.val)

def splitJoin {n : ℕ} (x : (SplitWord (σ:=σ)) n) : (MarkedWord (σ:=σ)) n :=
  let e := Nat.add_sub_of_le x.1.property.2
  e ▸ (joinMarked (σ:=σ)) x.2.1 x.2.2.1 x.2.2.2

omit [NeZero kLen] in
theorem splitJoin_starts {n : ℕ} (x : (SplitWord (σ:=σ)) n) :
    (FirstComponent (kLen:=kLen)) ((splitJoin (σ:=σ)) x).starts x.1.val x.2.2.1.val.starts
      (x.2.2.2.starts.map (x.1.val+·)) := by
  unfold splitJoin
  rw [starts_cast]
  exact (first_component_of_join (σ:=σ)) _ _ _ x.2.2.1.val.2.property x.2.2.1.property

omit [NeZero kLen] in
theorem cast_marked_injective {a b : ℕ} (e : a = b) :
    Function.Injective (fun x : (MarkedWord (σ:=σ)) a => (e ▸ x : (MarkedWord (σ:=σ)) b)) := by
  cases e
  exact fun _ _ h => h

omit [NeZero kLen] in
theorem splitJoin_injective (n : ℕ) : Function.Injective (splitJoin (σ:=σ) (n:=n)) := by
  rintro ⟨k,X⟩ ⟨l,Y⟩ h
  have h1 := (splitJoin_starts (σ:=σ)) (⟨k,X⟩ : (SplitWord (σ:=σ)) n)
  have h2 := (splitJoin_starts (σ:=σ)) (⟨l,Y⟩ : (SplitWord (σ:=σ)) n)
  rw [h] at h1
  have e : k = l := Subtype.ext ((first_component_unique (kLen:=kLen)) h1 h2).1
  subst l
  unfold splitJoin at h
  have he := (cast_marked_injective (σ:=σ)) (Nat.add_sub_of_le k.property.2) h
  have hxy := (joinMarked_injective (σ:=σ)) k.val (n-k.val) he
  cases hxy
  rfl


theorem splitJoin_surjective {n : ℕ} (hn : 0 < n) : Function.Surjective (splitJoin (σ:=σ) (n:=n)) := by
  intro x
  obtain ⟨k,hk,hkn,a,b,hjoin,ha,hb,hs⟩ :=
    (chain_first_component (kLen:=kLen)) x.starts (startsOf_strict _) hn
      (fun i hi => ((starts_bounded (σ:=σ)) x.2.property i hi).1)
  let e : k+(n-k) = n := Nat.add_sub_of_le hkn
  let y : (MarkedWord (σ:=σ)) (k+(n-k)) := e.symm ▸ x
  have hy : y.starts = x.starts := (starts_cast (σ:=σ)) e.symm _
  obtain ⟨S,A,B,hJ⟩ := joinMarked_at_cut (σ:=σ) (m := k) (n := n-k) y a b
    ⟨hjoin.trans hy.symm,ha,hb,hs⟩
  refine ⟨⟨⟨k,hk,hkn⟩,S,A,B⟩,?_⟩
  change (e ▸ (joinMarked (σ:=σ)) S A B : (MarkedWord (σ:=σ)) n) = x
  rw [hJ]
  exact eq_of_heq ((eqRec_heq e _).trans (eqRec_heq e.symm _))

noncomputable def splitEquiv {n : ℕ} (hn : 0 < n) : (SplitWord (σ:=σ)) n ≃ (MarkedWord (σ:=σ)) n :=
  Equiv.ofBijective (splitJoin (σ:=σ)) ⟨(splitJoin_injective (σ:=σ)) n,(splitJoin_surjective (σ:=σ)) hn⟩



instance (n : ℕ) : Fintype ((MarkedWord (σ:=σ)) n) := by
  classical
  unfold MarkedWord
  infer_instance

instance (n : ℕ) : Fintype ((PrefixWord (σ:=σ)) n) := by
  classical
  unfold PrefixWord
  infer_instance

instance (n : ℕ) : Finite (Cut n) :=
  Finite.of_injective (fun x : Cut n => (⟨x.val, by have := x.property.2; omega⟩ : Fin (n+1)))
    (fun x y h => Subtype.ext (congrArg Fin.val h))

instance (n : ℕ) : Fintype (Cut n) := Fintype.ofFinite _
def markSign {n : ℕ} (x : (MarkedWord (σ:=σ)) n) : ℤ := (-1) ^ x.2.val.card

def prefixWeight (n : ℕ) : ℤ := ∑ x : (PrefixWord (σ:=σ)) n, (markSign (σ:=σ)) x.val

omit [NeZero kLen] in
theorem sign_cast {a b : ℕ} (e : a = b) (x : (MarkedWord (σ:=σ)) a) :
    (markSign (σ:=σ)) (e ▸ x : (MarkedWord (σ:=σ)) b) = (markSign (σ:=σ)) x := by
  cases e
  rfl

omit [NeZero kLen] in
theorem sign_splitJoin {n : ℕ} (x : (SplitWord (σ:=σ)) n) :
    (markSign (σ:=σ)) ((splitJoin (σ:=σ)) x) = (markSign (σ:=σ)) x.2.2.1.val * (markSign (σ:=σ)) x.2.2.2 := by
  unfold splitJoin
  rw [sign_cast]
  exact marked_separation_sign _ _ _ _

omit [NeZero kLen] in
theorem marked_sum_avoidance (n : ℕ) : (∑ x : (MarkedWord (σ:=σ)) n, (markSign (σ:=σ)) x) = (avoidanceCount (σ:=σ)) n := by
  classical
  change (∑ x : Σ p : Perm n, {a : Finset (Fin n) // a ⊆ (occurrences (σ:=σ)) p}, _) = _
  rw [Fintype.sum_sigma]
  rw [← (signs_cancel (σ:=σ)) n]
  apply Finset.sum_congr rfl
  intro p _
  let e : {a : Finset (Fin n) // a ⊆ (occurrences (σ:=σ)) p} ≃ {a // a ∈ ((occurrences (σ:=σ)) p).powerset} :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset.symm)
  calc
    _ = ∑ x : {a // a ∈ ((occurrences (σ:=σ)) p).powerset}, (-1 : ℤ)^x.val.card :=
      Fintype.sum_equiv e (fun x => (-1 : ℤ)^x.val.card) (fun x => (-1 : ℤ)^x.val.card) (fun _ => rfl)
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun a : Finset (Fin n) => (-1 : ℤ)^a.card)

theorem avoidance_recurrence {n : ℕ} (hn : 0 < n) :
    ((avoidanceCount (σ:=σ)) n : ℤ) = ∑ k : Cut n, ((n.choose k.val : ℤ) *
      (prefixWeight (σ:=σ)) k.val * (avoidanceCount (σ:=σ)) (n-k.val)) := by
  classical
  rw [← marked_sum_avoidance]
  rw [← Equiv.sum_comp ((splitEquiv (σ:=σ)) hn) markSign]
  change (∑ x : (SplitWord (σ:=σ)) n, (markSign (σ:=σ)) ((splitJoin (σ:=σ)) x)) = _
  simp only [sign_splitJoin]
  change (∑ x : Σ k : Cut n, ValueBlock k.val (n-k.val) × (PrefixWord (σ:=σ)) k.val × (MarkedWord (σ:=σ)) (n-k.val),
      (markSign (σ:=σ)) x.2.2.1.val * (markSign (σ:=σ)) x.2.2.2) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rcases k with ⟨k,hk⟩
  change (∑ x : ValueBlock k (n-k) × (PrefixWord (σ:=σ)) k × (MarkedWord (σ:=σ)) (n-k),
    (markSign (σ:=σ)) x.2.1.val * (markSign (σ:=σ)) x.2.2) = (n.choose k : ℤ) * (prefixWeight (σ:=σ)) k * (avoidanceCount (σ:=σ)) (n-k)
  simp only [Fintype.sum_prod_type]
  have hkn := Nat.add_sub_of_le hk.2
  have h1 (a : (PrefixWord (σ:=σ)) k) :
      (∑ b : (MarkedWord (σ:=σ)) (n-k), (markSign (σ:=σ)) a.val * (markSign (σ:=σ)) b) =
        (markSign (σ:=σ)) a.val * (avoidanceCount (σ:=σ)) (n-k) :=
    (Finset.mul_sum _ _ _).symm.trans (congrArg ((markSign (σ:=σ)) a.val * ·) ((marked_sum_avoidance (σ:=σ)) _))
  have h2 : (∑ a : (PrefixWord (σ:=σ)) k, (markSign (σ:=σ)) a.val * ((avoidanceCount (σ:=σ)) (n-k) : ℤ)) =
      (prefixWeight (σ:=σ)) k * (avoidanceCount (σ:=σ)) (n-k) := (Finset.sum_mul _ _ _).symm
  simp only [h1,h2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,valueBlock_card,hkn]
  ring



def avoidCoeff (n : ℕ) : ℝ := ((avoidanceCount (σ:=σ)) n : ℝ) / (n.factorial : ℝ)
def prefixCoeff (n : ℕ) : ℝ := if n = 0 then 0 else
  ((prefixWeight (σ:=σ)) n : ℝ) / (n.factorial : ℝ)

theorem choose_factorial_normalize {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    (n.choose k : ℝ) * a * b / n.factorial =
      (a/k.factorial) * (b/(n-k).factorial) := by
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n-k).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    _ = (a*b) * ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ)) := by ring
    _ = _ := by rw [h]

theorem normalized_avoidance_recurrence {n : ℕ} (hn : 0 < n) :
    (avoidCoeff (σ:=σ)) n = ∑ k ∈ Finset.range (n+1), (prefixCoeff (σ:=σ)) k * (avoidCoeff (σ:=σ)) (n-k) := by
  classical
  have h := (avoidance_recurrence (σ:=σ)) hn
  have hh := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hh
  unfold avoidCoeff at *
  rw [hh, Finset.sum_div, Finset.sum_range_succ']
  have hz : (prefixCoeff (σ:=σ)) 0 = 0 := by simp [prefixCoeff]
  rw [hz, zero_mul, add_zero]
  apply Finset.sum_bij (fun (k : Cut n) _ => k.val-1)
  · intro k _
    exact Finset.mem_range.mpr (by have := k.property.2; omega)
  · intro k _ j _ he
    apply Subtype.ext
    have := k.property.1
    have := j.property.1
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨⟨j+1,by omega,by omega⟩,Finset.mem_univ _,by simp⟩
  · intro k _
    have hk : k.val-1+1 = k.val := by have := k.property.1; omega
    rw [hk,prefixCoeff,ite_eq_right (by have := k.property.1; omega)]
    exact choose_factorial_normalize k.property.2 _ _

def avoidanceEGF : PowerSeries ℝ := PowerSeries.mk (avoidCoeff (σ:=σ))
def prefixEGF : PowerSeries ℝ := PowerSeries.mk (prefixCoeff (σ:=σ))

omit [NeZero kLen] in
theorem avoidCoeff_zero : (avoidCoeff (σ:=σ)) 0 = 1 := by
  classical
  have hh (p : Perm 0) : (occurrences (σ:=σ)) p = ∅ := by ext i; exact Fin.elim0 i
  simp [avoidCoeff,avoidanceCount,hh]

theorem avoid_inverse_eq : (avoidanceEGF (σ:=σ))⁻¹ = 1 - (prefixEGF (σ:=σ)) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one ?_).mpr
  · have hc : (prefixEGF (σ:=σ)) * (avoidanceEGF (σ:=σ)) = (avoidanceEGF (σ:=σ)) - 1 := by
      ext n
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [avoidanceEGF,prefixEGF,PowerSeries.coeff_mk,map_sub,PowerSeries.coeff_one]
      cases n with
      | zero => simp [prefixCoeff,avoidCoeff_zero]
      | succ n =>
        simp only [Nat.succ_ne_zero,ite_false,sub_zero]
        exact ((normalized_avoidance_recurrence (σ:=σ)) (Nat.succ_pos n)).symm
    rw [sub_mul,one_mul,hc]
    abel
  · change PowerSeries.constantCoeff (avoidanceEGF (σ:=σ)) ≠ 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [avoidanceEGF,avoidCoeff_zero]



/-- Proper overlap at shift d when two copies of a pattern agree. -/
def overlapPattern (σ : Perm kLen) (d : ℕ) : Prop :=
  ∀ i j : Fin (kLen-d),
    σ ⟨d+i.val,by omega⟩ < σ ⟨d+j.val,by omega⟩ ↔
      σ ⟨i.val,by omega⟩ < σ ⟨j.val,by omega⟩

omit [NeZero kLen] in
theorem overlap_of_two_matches (f : ℕ → ℕ) (s d : ℕ)
    (h1 : hasGeneralPattern (σ:=σ) f s) (h2 : hasGeneralPattern (σ:=σ) f (s+d)) :
    overlapPattern σ d := by
  intro i j
  have hi : d + i.val < kLen := by omega
  have hj : d + j.val < kLen := by omega
  have hh := h1 ⟨d+i.val,hi⟩ ⟨d+j.val,hj⟩
  have hh' := h2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  change f (s+(d+i.val)) < f (s+(d+j.val)) ↔ _ at hh
  simp only [Nat.add_assoc] at hh'
  exact hh.symm.trans hh'

omit [NeZero kLen] in
theorem general_overlap_length_parity (d : ℕ)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (f : ℕ → ℕ) (i : ℕ) (t : List ℕ)
    (hst : (i::t).Pairwise (· < ·))
    (hc : ((i+kLen) :: t.map (·+kLen)).IsChain (fun x y => y < x+kLen))
    (hp : ∀ j ∈ i::t, hasGeneralPattern (σ:=σ) f j) :
    ∃ k, endOf (kLen:=kLen) (i+kLen) t = i+kLen+d*k ∧ k%2=t.length%2 := by
  induction t generalizing i with
  | nil => exact ⟨0,by simp [endOf]⟩
  | cons j t ih =>
    rw [List.map_cons,List.isChain_cons_cons] at hc
    have hpair := List.pairwise_cons.mp hst
    have hl : i < j := hpair.1 _ (by simp)
    have hp' : ∀ k ∈ j::t, hasGeneralPattern (σ:=σ) f k := fun k hk => hp k (by simp [hk])
    have hd : j-i < kLen := by have := hc.1; omega
    have hnext : hasGeneralPattern (σ:=σ) f (i+(j-i)) := by
      simpa [Nat.add_sub_of_le hl.le] using hp' j (by simp)
    have hallowed := rule (j-i) (by omega) hd (overlap_of_two_matches f i (j-i) (hp i (by simp)) hnext)
    obtain ⟨v,hv,hm⟩ := hallowed
    obtain ⟨u,hu,hu'⟩ := ih j hpair.2 hc.2 hp'
    refine ⟨v+u,?_,?_⟩
    · rw [endOf_cons,hu,Nat.mul_add]
      omega
    · simp only [List.length_cons]
      omega

omit [NeZero kLen] in
theorem starts_length {n : ℕ} (a : Finset (Fin n)) :
    (startsOf a).length = a.card := by
  simp [startsOf,Finset.card_image_of_injective _ Fin.val_injective]

omit [NeZero kLen] in
theorem prefix_sign_of_gap_class (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    {n : ℕ} (hn : 1 < n) (x : PrefixWord (σ:=σ) n) :
    markSign (σ:=σ) x.val = (-1 : ℤ)^((n-kLen)/d+1) := by
  rcases x.property with ⟨rfl,_⟩ | ⟨t,he,hn',hc⟩
  · omega
  have hp (j : ℕ) (hj : j ∈ 0::t) : hasGeneralPattern (σ:=σ) (permSeq x.val.1) j :=
    (starts_bounded (σ:=σ) x.val.2.property j (he.symm ▸ hj)).2
  have hst : (0::t).Pairwise (· < ·) := he ▸ startsOf_strict x.val.2.val
  obtain ⟨D,hD,par⟩ := general_overlap_length_parity d rule _ 0 t hst (by simpa using hc) hp
  simp only [zero_add] at hD
  rw [hn'] at hD
  have hDiv : (n-kLen)/d = D := by rw [hD,Nat.add_sub_cancel_left,Nat.mul_comm,Nat.mul_div_cancel _ hd]
  have hcard : x.val.2.val.card = t.length+1 := by rw [← starts_length,he,List.length_cons]
  unfold markSign
  rw [hcard,hDiv]
  have E (u : ℕ) : (-1:ℤ)^u = (-1)^ (u%2) := by
    conv_lhs => rw [← Nat.mod_add_div u 2]
    rw [pow_add,pow_mul]
    norm_num
  rw [E (t.length+1),E (D+1)]
  congr 1
  omega

#print axioms general_overlap_length_parity
#print axioms prefix_sign_of_gap_class


omit [NeZero kLen] in
theorem absolute_prefix_coeff (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    {n : ℕ} (hn : 1<n) :
    |prefixCoeff (σ:=σ) n| = (Fintype.card (PrefixWord (σ:=σ) n) : ℝ)/n.factorial := by
  have E : prefixWeight (σ:=σ) n = (Fintype.card (PrefixWord (σ:=σ) n):ℤ)*(-1)^((n-kLen)/d+1) := by
    unfold prefixWeight
    simp_rw [prefix_sign_of_gap_class d hd rule hn]
    simp
  have hN : n≠0 := by omega
  unfold prefixCoeff
  rw [ite_eq_right hN,E,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rfl

theorem absolute_reciprocal_coeff (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    {n : ℕ} (hn : 1<n) :
    |PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹)| =
      (Fintype.card (PrefixWord (σ:=σ) n) : ℝ)/n.factorial := by
  rw [avoid_inverse_eq,map_sub,PowerSeries.coeff_one,ite_eq_right (by omega : n≠0),zero_sub,
    abs_neg]
  simp only [prefixEGF,PowerSeries.coeff_mk]
  exact absolute_prefix_coeff d hd rule hn

#print axioms absolute_reciprocal_coeff


omit [NeZero kLen] in
theorem prefixCard_le (n : ℕ) :
    Fintype.card (PrefixWord (σ:=σ) n) ≤ n.factorial * 2^n := by
  classical
  let F : PrefixWord (σ:=σ) n → Perm n × Finset (Fin n) :=
    fun w => (w.val.1,w.val.2.val)
  have hF : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    have ep : x.val.1=y.val.1 := congrArg Prod.fst he
    cases x with
    | mk x hx =>
      cases y with
      | mk y hy =>
        cases x with
        | mk px sx =>
          cases y with
          | mk py sy =>
            dsimp only at ep
            subst py
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.snd he)))
  simpa [Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,Fintype.card_perm]
    using Fintype.card_le_of_injective F hF

omit [NeZero kLen] in
theorem prefixCoeff_abs_upper (n : ℕ) :
    |prefixCoeff (σ:=σ) n| ≤ (2:ℝ)^n := by
  classical
  by_cases hn : n=0
  · simp [hn,prefixCoeff]
  have E : |(prefixWeight (σ:=σ) n:ℝ)| ≤ (Fintype.card (PrefixWord (σ:=σ) n):ℝ) := by
    unfold prefixWeight
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ x : PrefixWord (σ:=σ) n, |(markSign (σ:=σ) x.val:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp [markSign,Int.cast_pow,abs_pow]
  unfold prefixCoeff
  rw [ite_eq_right hn,abs_div]
  have hp : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have H := prefixCard_le (σ:=σ) n
  have H' : (Fintype.card (PrefixWord (σ:=σ) n):ℝ) ≤ (n.factorial:ℝ)*2^n := by exact_mod_cast H
  exact E.trans (by simpa only [mul_comm] using H')

theorem reciprocal_coeff_abs_upper (n : ℕ) :
    |PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹)| ≤ (2:ℝ)^n := by
  rw [avoid_inverse_eq,map_sub,PowerSeries.coeff_one]
  by_cases h : n=0
  · subst n
    simp [prefixEGF,prefixCoeff]
  · rw [ite_eq_right h,zero_sub,abs_neg]
    simp only [prefixEGF,PowerSeries.coeff_mk]
    exact prefixCoeff_abs_upper n

#print axioms reciprocal_coeff_abs_upper

#print axioms avoid_inverse_eq
end
end KiwiLean.Wave5_6.General
