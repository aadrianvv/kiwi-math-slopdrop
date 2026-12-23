module

public import KiwiLean.S0696.UniqueSums
public import KiwiLean.S0696.Modular
public import KiwiLean.S0696.Gray
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

def listPerm (l : List (Fin D)) (nd : l.Nodup) (hall : ∀ x, x ∈ l)
    (hlen : l.length = D) : Equiv.Perm (Fin D) :=
  (finCongr hlen.symm).trans (nd.getEquivOfForallMemList l hall)

def listVector (l : List (Fin D)) (nd : l.Nodup) (hall : ∀ x, x ∈ l)
    (hlen : l.length = D) : Fin D → ℤ :=
  permVec (listPerm l nd hall hlen).symm

lemma listVector_apply (l : List (Fin D)) (nd : l.Nodup) (hall : ∀ x, x ∈ l)
    (hlen : l.length = D) (x : Fin D) :
    listVector l nd hall hlen x = ((l.idxOf x + 1 : ℕ) : ℤ) := by
  rfl

lemma idxOf_left_of_adjSwap {l : List (Fin D)} {pre post : List (Fin D)} {x y : Fin D}
    (hl : l = pre ++ x :: y :: post) (nd : l.Nodup) :
    l.idxOf x = pre.length ∧ l.idxOf y = pre.length + 1 := by
  have hxpos : pre.length < l.length := by subst l; simp
  have hypos : pre.length + 1 < l.length := by subst l; simp
  have hxget : l[pre.length] = x := by subst l; simp
  have hyget : l[pre.length + 1] = y := by subst l; simp
  have hx := nd.idxOf_getElem pre.length hxpos
  have hy := nd.idxOf_getElem (pre.length + 1) hypos
  rw [hxget] at hx
  rw [hyget] at hy
  exact ⟨hx, hy⟩

lemma idxOf_right_of_adjSwap {l' : List (Fin D)} {pre post : List (Fin D)} {x y : Fin D}
    (hl' : l' = pre ++ y :: x :: post) (nd' : l'.Nodup) :
    l'.idxOf x = pre.length + 1 ∧ l'.idxOf y = pre.length := by
  have hxpos : pre.length + 1 < l'.length := by subst l'; simp
  have hypos : pre.length < l'.length := by subst l'; simp
  have hxget : l'[pre.length + 1] = x := by subst l'; simp
  have hyget : l'[pre.length] = y := by subst l'; simp
  have hx := nd'.idxOf_getElem (pre.length + 1) hxpos
  have hy := nd'.idxOf_getElem pre.length hypos
  rw [hxget] at hx
  rw [hyget] at hy
  exact ⟨hx, hy⟩

lemma idxOf_swap_others {l l' : List (Fin D)} {pre post : List (Fin D)} {x y z : Fin D}
    (hl : l = pre ++ x :: y :: post) (hl' : l' = pre ++ y :: x :: post)
    (hzx : z ≠ x) (hzy : z ≠ y) : l.idxOf z = l'.idxOf z := by
  subst l
  subst l'
  have hzx' : x ≠ z := Ne.symm hzx
  have hzy' : y ≠ z := Ne.symm hzy
  by_cases hzpre : z ∈ pre <;> simp_all [List.idxOf_append]

lemma normalSwap_listVector {l l' : List (Fin D)}
    (nd : l.Nodup) (nd' : l'.Nodup) (hall : ∀ x, x ∈ l) (hall' : ∀ x, x ∈ l')
    (hlen : l.length = D) (hlen' : l'.length = D) (h : AdjSwap l l') :
    NormalSwap (listVector l nd hall hlen) (listVector l' nd' hall' hlen') := by
  obtain ⟨pre, post, x, y, rfl, rfl⟩ := h
  have htail : (x :: y :: post).Nodup := (List.nodup_append.mp nd).2.1
  have hxnot : x ∉ y :: post := (List.nodup_cons.mp htail).1
  have hxy : x ≠ y := by
    intro heq
    apply hxnot
    simp [heq]
  have hleft := idxOf_left_of_adjSwap (l := pre ++ x :: y :: post) rfl nd
  have hright := idxOf_right_of_adjSwap (l' := pre ++ y :: x :: post) rfl nd'
  refine ⟨x, y, (pre.length : ℤ) + 1, hxy, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [listVector_apply, hleft.1]
    omega
  · rw [listVector_apply, hright.1]
    omega
  · rw [listVector_apply, hleft.2]
    omega
  · rw [listVector_apply, hright.2]
    omega
  · intro z hzx hzy
    have ho := idxOf_swap_others (l := pre ++ x :: y :: post) (l' := pre ++ y :: x :: post)
      (pre := pre) (post := post) (x := x) (y := y) (z := z) rfl rfl hzx hzy
    simp only [listVector_apply, ho]

lemma exists_listVector (l : List (Fin D)) (nd : l.Nodup) (hall : ∀ x, x ∈ l)
    (hlen : l.length = D) : ∃ σ, listVector l nd hall hlen = permVec σ := by
  exact ⟨(listPerm l nd hall hlen).symm, rfl⟩

lemma listPerm_apply (l : List (Fin D)) (nd : l.Nodup) (hall : ∀ x, x ∈ l)
    (hlen : l.length = D) (j : Fin D) :
    listPerm l nd hall hlen j = l.get (Fin.cast hlen.symm j) := by
  rfl

lemma listVector_injective {l l' : List (Fin D)}
    (nd : l.Nodup) (nd' : l'.Nodup) (hall : ∀ x, x ∈ l) (hall' : ∀ x, x ∈ l')
    (hlen : l.length = D) (hlen' : l'.length = D)
    (h : listVector l nd hall hlen = listVector l' nd' hall' hlen') : l = l' := by
  have hp := permVec_perm_injective (D := D) h
  have hp' : listPerm l nd hall hlen = listPerm l' nd' hall' hlen' := by
    have hs := congrArg (fun σ : Equiv.Perm (Fin D) ↦ σ.symm) hp
    simpa using hs
  apply List.ext_get (hlen.trans hlen'.symm)
  intro n hn hn'
  let j : Fin D := ⟨n, by rwa [← hlen]⟩
  have hj := congrArg (fun σ : Equiv.Perm (Fin D) ↦ σ j) hp'
  simpa [listPerm_apply, j, Fin.cast] using hj

lemma perm_of_mem_gray_finRange {l : List (Fin D)} (h : l ∈ gray (List.finRange D)) :
    l.Perm (List.finRange D) := by
  exact mem_gray_iff.mp h

lemma nodup_of_mem_gray_finRange {l : List (Fin D)} (h : l ∈ gray (List.finRange D)) :
    l.Nodup := by
  exact (perm_of_mem_gray_finRange h).nodup_iff.mpr (List.nodup_finRange D)

lemma mem_of_mem_gray_finRange {l : List (Fin D)} (h : l ∈ gray (List.finRange D))
    (x : Fin D) : x ∈ l := by
  exact (perm_of_mem_gray_finRange h).mem_iff.mpr (List.mem_finRange x)

lemma length_of_mem_gray_finRange {l : List (Fin D)} (h : l ∈ gray (List.finRange D)) :
    l.length = D := by
  exact (perm_of_mem_gray_finRange h).length_eq.trans List.length_finRange

noncomputable def vectorOfList (l : List (Fin D)) : Fin D → ℤ := by
  classical
  exact if h : l ∈ gray (List.finRange D) then
    listVector l (nodup_of_mem_gray_finRange h) (mem_of_mem_gray_finRange h)
      (length_of_mem_gray_finRange h)
  else 0

def grayVectors (D : ℕ) : List (Fin D → ℤ) :=
  (gray (List.finRange D)).map vectorOfList

lemma vectorOfList_of_mem {l : List (Fin D)} (h : l ∈ gray (List.finRange D)) :
    vectorOfList l = listVector l (nodup_of_mem_gray_finRange h) (mem_of_mem_gray_finRange h)
      (length_of_mem_gray_finRange h) := by
  classical
  simp [vectorOfList, h]

lemma normalSwap_vectorOfList {l l' : List (Fin D)}
    (hl : l ∈ gray (List.finRange D)) (hl' : l' ∈ gray (List.finRange D))
    (h : AdjSwap l l') : NormalSwap (vectorOfList l) (vectorOfList l') := by
  rw [vectorOfList_of_mem hl, vectorOfList_of_mem hl']
  exact normalSwap_listVector (nodup_of_mem_gray_finRange hl) (nodup_of_mem_gray_finRange hl')
    (mem_of_mem_gray_finRange hl) (mem_of_mem_gray_finRange hl')
    (length_of_mem_gray_finRange hl) (length_of_mem_gray_finRange hl') h

lemma vectorOfList_injective_of_mem {l l' : List (Fin D)}
    (hl : l ∈ gray (List.finRange D)) (hl' : l' ∈ gray (List.finRange D))
    (h : vectorOfList l = vectorOfList l') : l = l' := by
  rw [vectorOfList_of_mem hl, vectorOfList_of_mem hl'] at h
  exact listVector_injective (nodup_of_mem_gray_finRange hl) (nodup_of_mem_gray_finRange hl')
    (mem_of_mem_gray_finRange hl) (mem_of_mem_gray_finRange hl')
    (length_of_mem_gray_finRange hl) (length_of_mem_gray_finRange hl') h

lemma adjChain_map_on {R : α → α → Prop} {S : β → β → Prop} {l : List α}
    (h : AdjChain R l) (f : α → β)
    (hf : ∀ a, a ∈ l → ∀ b, b ∈ l → R a b → S (f a) (f b)) :
    AdjChain S (l.map f) := by
  induction h with
  | nil => exact .nil
  | singleton a => exact .singleton _
  | @cons a b l hab hchain ih =>
    apply AdjChain.cons (hf a (by simp) b (by simp) hab)
    apply ih
    intro x hx y hy hxy
    exact hf x (by simp [hx]) y (by simp [hy]) hxy

lemma adjChain_grayVectors (D : ℕ) : AdjChain NormalSwap (grayVectors D) := by
  apply adjChain_map_on (adjChain_gray (List.finRange D)) vectorOfList
  intro a ha b hb hab
  exact normalSwap_vectorOfList ha hb hab

lemma nodup_grayVectors (D : ℕ) : (grayVectors D).Nodup := by
  apply List.Nodup.map_on ?_ (nodup_gray (List.nodup_finRange D))
  intro a ha b hb hab
  exact vectorOfList_injective_of_mem ha hb hab

lemma length_grayVectors (D : ℕ) : (grayVectors D).length = D.factorial := by
  rw [grayVectors, List.length_map, length_gray, List.length_finRange]

def CyclicNormalSwap (l : List (Fin D → ℤ)) : Prop :=
  ∃ a b, l.getLast? = some a ∧ l.head? = some b ∧ NormalSwap a b

lemma cyclicNormalSwap_grayVectors (D : ℕ) (hd : 2 ≤ D) :
    CyclicNormalSwap (grayVectors D) := by
  have hlen : 2 ≤ (List.finRange D).length := by simpa using hd
  obtain ⟨a, b, ha, hb, hab⟩ := cyclicAdjSwap_gray (List.finRange D) hlen
  have haMem := List.mem_of_getLast? ha
  have hbMem := List.mem_of_head? hb
  refine ⟨vectorOfList a, vectorOfList b, ?_, ?_, normalSwap_vectorOfList haMem hbMem hab⟩
  · simp [grayVectors, ha]
  · simp [grayVectors, hb]

lemma idxOf_third {l : List (Fin D)} {pre post : List (Fin D)} {x y z : Fin D}
    (hl : l = pre ++ x :: y :: z :: post) (nd : l.Nodup) :
    l.idxOf z = pre.length + 2 := by
  have hpos : pre.length + 2 < l.length := by subst l; simp
  have hget : l[pre.length + 2] = z := by subst l; simp
  have h := nd.idxOf_getElem (pre.length + 2) hpos
  rw [hget] at h
  exact h

lemma doubleAdjSwap_skipCycle {l0 l1 l2 : List (Fin D)} {pre post : List (Fin D)}
    {x y z : Fin D}
    (nd0 : l0.Nodup) (nd1 : l1.Nodup) (nd2 : l2.Nodup)
    (hall0 : ∀ w, w ∈ l0) (hall1 : ∀ w, w ∈ l1) (hall2 : ∀ w, w ∈ l2)
    (hlen0 : l0.length = D) (hlen1 : l1.length = D) (hlen2 : l2.length = D)
    (h0 : l0 = pre ++ x :: y :: z :: post) (h1 : l1 = pre ++ x :: z :: y :: post)
    (h2 : l2 = pre ++ z :: x :: y :: post) :
    NormalSwap (listVector l0 nd0 hall0 hlen0) (listVector l1 nd1 hall1 hlen1) ∧
    NormalSwap (listVector l1 nd1 hall1 hlen1) (listVector l2 nd2 hall2 hlen2) ∧
    SkipCycle (listVector l0 nd0 hall0 hlen0) (listVector l2 nd2 hall2 hlen2) := by
  subst l0
  subst l1
  subst l2
  have hmove01 : AdjSwap (pre ++ x :: y :: z :: post) (pre ++ x :: z :: y :: post) := by
    refine ⟨pre ++ [x], post, y, z, ?_, ?_⟩ <;> simp [List.append_assoc]
  have hmove12 : AdjSwap (pre ++ x :: z :: y :: post) (pre ++ z :: x :: y :: post) :=
    ⟨pre, y :: post, x, z, rfl, rfl⟩
  have hnormal01 := normalSwap_listVector nd0 nd1 hall0 hall1 hlen0 hlen1 hmove01
  have hnormal12 := normalSwap_listVector nd1 nd2 hall1 hall2 hlen1 hlen2 hmove12
  refine ⟨hnormal01, hnormal12, ?_⟩
  have htail : (x :: y :: z :: post).Nodup := (List.nodup_append.mp nd0).2.1
  have hxnot : x ∉ y :: z :: post := (List.nodup_cons.mp htail).1
  have hynot : y ∉ z :: post := (List.nodup_cons.mp (List.nodup_cons.mp htail).2).1
  have hxy : x ≠ y := by intro h; apply hxnot; simp [h]
  have hxz : x ≠ z := by intro h; apply hxnot; simp [h]
  have hyz : y ≠ z := by intro h; apply hynot; simp [h]
  have hleftx := (idxOf_left_of_adjSwap (l := pre ++ x :: y :: z :: post)
    (post := z :: post) rfl nd0)
  have hleftz := idxOf_third (l := pre ++ x :: y :: z :: post) rfl nd0
  have hrightz := (idxOf_left_of_adjSwap (l := pre ++ z :: x :: y :: post)
    (x := z) (y := x) (post := y :: post) rfl nd2)
  have hrighty := idxOf_third (l := pre ++ z :: x :: y :: post)
    (x := z) (y := x) (z := y) rfl nd2
  refine ⟨x, z, y, (pre.length : ℤ) + 1, hxz, hxy, Ne.symm hyz, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [listVector_apply, hleftx.1]
    omega
  · rw [listVector_apply, hrightz.2]
    omega
  · rw [listVector_apply, hleftz]
    omega
  · rw [listVector_apply, hrightz.1]
    omega
  · rw [listVector_apply, hleftx.2]
    omega
  · rw [listVector_apply, hrighty]
    omega
  · intro w hwx hwz hwy
    have h01 := idxOf_swap_others (l := pre ++ x :: y :: z :: post)
      (l' := pre ++ x :: z :: y :: post) (pre := pre ++ [x]) (post := post)
      (x := y) (y := z) (z := w) (by simp [List.append_assoc]) (by simp [List.append_assoc]) hwy hwz
    have h12 := idxOf_swap_others (l := pre ++ x :: z :: y :: post)
      (l' := pre ++ z :: x :: y :: post) (pre := pre) (post := y :: post)
      (x := x) (y := z) (z := w) rfl rfl hwx hwz
    simp only [listVector_apply, h01, h12]

end

end KiwiLean.S0696
