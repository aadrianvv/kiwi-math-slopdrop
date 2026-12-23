module

public import KiwiLean.S0696.Counts
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

lemma mem_eraseIdx_or_eq_getElem {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length)
    (v : α) (hv : v ∈ l) : v ∈ l.eraseIdx k ∨ v = l[k] := by
  by_cases h : v ∈ l.eraseIdx k
  · exact Or.inl h
  · right
    rw [List.mem_eraseIdx_iff_getElem?] at h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    by_cases hik : i = k
    · subst i
      obtain ⟨hlen, heq⟩ := List.getElem?_eq_some_iff.mp hi
      exact heq.symm
    · exact (h ⟨i, hik, hi⟩).elim

lemma vectorOfList_mem_grayVectors {l : List (Fin D)}
    (hl : l ∈ gray (List.finRange D)) : vectorOfList l ∈ grayVectors D := by
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

structure GraySwapPair (D : ℕ) (r u : Fin D) where
  rest : List (Fin D)
  perm : (r :: u :: rest).Perm (List.finRange D)

theorem GraySwapPair.permSwap {r u : Fin D} (p : GraySwapPair D r u) :
    (u :: r :: p.rest).Perm (List.finRange D) :=
  (List.Perm.swap r u p.rest).trans p.perm

def GraySwapPair.p {r u : Fin D} (pair : GraySwapPair D r u) : Fin D → ℤ :=
  vectorOfList (r :: u :: pair.rest)

def GraySwapPair.q {r u : Fin D} (pair : GraySwapPair D r u) : Fin D → ℤ :=
  vectorOfList (u :: r :: pair.rest)

lemma GraySwapPair.mem_gray_p {r u : Fin D} (pair : GraySwapPair D r u) :
    r :: u :: pair.rest ∈ gray (List.finRange D) :=
  mem_gray_iff.mpr pair.perm

lemma GraySwapPair.mem_gray_q {r u : Fin D} (pair : GraySwapPair D r u) :
    u :: r :: pair.rest ∈ gray (List.finRange D) :=
  mem_gray_iff.mpr pair.permSwap

lemma GraySwapPair.p_mem_grayVectors {r u : Fin D} (pair : GraySwapPair D r u) :
    pair.p ∈ grayVectors D :=
  vectorOfList_mem_grayVectors pair.mem_gray_p

lemma GraySwapPair.q_mem_grayVectors {r u : Fin D} (pair : GraySwapPair D r u) :
    pair.q ∈ grayVectors D :=
  vectorOfList_mem_grayVectors pair.mem_gray_q

lemma GraySwapPair.disjoint {r u : Fin D} (hru : r ≠ u)
    (pair₁ pair₂ : GraySwapPair D r u) (hrest : pair₁.rest ≠ pair₂.rest) :
    pair₁.p ≠ pair₂.p ∧ pair₁.p ≠ pair₂.q ∧ pair₁.q ≠ pair₂.p ∧ pair₁.q ≠ pair₂.q := by
  have hp := pair₁.mem_gray_p
  have hq := pair₁.mem_gray_q
  have hp₂ := pair₂.mem_gray_p
  have hq₂ := pair₂.mem_gray_q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hl := vectorOfList_injective_of_mem hp hp₂ h
    apply hrest
    simpa using congrArg (fun l ↦ l.drop 2) hl
  · intro h
    have hl := vectorOfList_injective_of_mem hp hq₂ h
    have hh := congrArg (fun l ↦ l.head?) hl
    simp at hh
    exact hru hh
  · intro h
    have hl := vectorOfList_injective_of_mem hq hp₂ h
    have hh := congrArg (fun l ↦ l.head?) hl
    simp at hh
    exact hru hh.symm
  · intro h
    have hl := vectorOfList_injective_of_mem hq hq₂ h
    apply hrest
    simpa using congrArg (fun l ↦ l.drop 2) hl

lemma exists_surviving_graySwapPair {r u : Fin D}
    (pair₁ pair₂ : GraySwapPair D r u)
    (hdisj : pair₁.p ≠ pair₂.p ∧ pair₁.p ≠ pair₂.q ∧ pair₁.q ≠ pair₂.p ∧ pair₁.q ≠ pair₂.q)
    (hk : 1 < (grayVectors D).length) :
    (pair₁.p ∈ deletedGrayVectors D ∧ pair₁.q ∈ deletedGrayVectors D) ∨
      (pair₂.p ∈ deletedGrayVectors D ∧ pair₂.q ∈ deletedGrayVectors D) := by
  have hk' : 1 < (grayVectors D).length := hk
  by_cases h₁ : pair₁.p ∈ deletedGrayVectors D ∧ pair₁.q ∈ deletedGrayVectors D
  · exact Or.inl h₁
  by_cases h₂ : pair₂.p ∈ deletedGrayVectors D ∧ pair₂.q ∈ deletedGrayVectors D
  · exact Or.inr h₂
  have h₁' : pair₁.p = (grayVectors D)[1] ∨ pair₁.q = (grayVectors D)[1] := by
    by_cases hp : pair₁.p ∈ deletedGrayVectors D
    · right
      exact (mem_eraseIdx_or_eq_getElem (grayVectors D) 1 hk' pair₁.q pair₁.q_mem_grayVectors).resolve_left
        (fun hq ↦ h₁ ⟨hp, hq⟩)
    · left
      exact (mem_eraseIdx_or_eq_getElem (grayVectors D) 1 hk' pair₁.p pair₁.p_mem_grayVectors).resolve_left hp
  have h₂' : pair₂.p = (grayVectors D)[1] ∨ pair₂.q = (grayVectors D)[1] := by
    by_cases hp : pair₂.p ∈ deletedGrayVectors D
    · right
      exact (mem_eraseIdx_or_eq_getElem (grayVectors D) 1 hk' pair₂.q pair₂.q_mem_grayVectors).resolve_left
        (fun hq ↦ h₂ ⟨hp, hq⟩)
    · left
      exact (mem_eraseIdx_or_eq_getElem (grayVectors D) 1 hk' pair₂.p pair₂.p_mem_grayVectors).resolve_left hp
  rcases h₁' with h₁' | h₁' <;> rcases h₂' with h₂' | h₂' <;> simp_all

def coordUnit (r : Fin D) : Fin D → ℤ :=
  fun j ↦ if j = r then 1 else 0

lemma GraySwapPair.sub_eq {r u : Fin D} (hru : r ≠ u) (pair : GraySwapPair D r u) :
    pair.p - pair.q = coordUnit u - coordUnit r := by
  funext j
  by_cases hjr : j = r
  · subst j
    have hpidx := idxOf_left_of_adjSwap (l := r :: u :: pair.rest) (pre := [])
      (post := pair.rest) (x := r) (y := u) rfl (nodup_of_mem_gray_finRange pair.mem_gray_p)
    have hqidx := idxOf_right_of_adjSwap (l' := u :: r :: pair.rest) (pre := [])
      (post := pair.rest) (x := r) (y := u) rfl (nodup_of_mem_gray_finRange pair.mem_gray_q)
    simp only [GraySwapPair.p, GraySwapPair.q, Pi.sub_apply]
    rw [vectorOfList_of_mem pair.mem_gray_p, vectorOfList_of_mem pair.mem_gray_q]
    rw [listVector_apply, listVector_apply, hpidx.1, hqidx.1]
    simp [coordUnit, hru]
  · by_cases Hju : j = u
    · subst j
      have hpidx := idxOf_left_of_adjSwap (l := r :: u :: pair.rest) (pre := [])
        (post := pair.rest) (x := r) (y := u) rfl (nodup_of_mem_gray_finRange pair.mem_gray_p)
      have hqidx := idxOf_right_of_adjSwap (l' := u :: r :: pair.rest) (pre := [])
        (post := pair.rest) (x := r) (y := u) rfl (nodup_of_mem_gray_finRange pair.mem_gray_q)
      simp only [GraySwapPair.p, GraySwapPair.q, Pi.sub_apply]
      rw [vectorOfList_of_mem pair.mem_gray_p, vectorOfList_of_mem pair.mem_gray_q]
      rw [listVector_apply, listVector_apply, hpidx.2, hqidx.2]
      simp [coordUnit, hru.symm]
    · have hidx := idxOf_swap_others (l := r :: u :: pair.rest) (l' := u :: r :: pair.rest)
        (pre := []) (post := pair.rest) (x := r) (y := u) (z := j) rfl rfl hjr Hju
      simp only [GraySwapPair.p, GraySwapPair.q, Pi.sub_apply]
      rw [vectorOfList_of_mem pair.mem_gray_p, vectorOfList_of_mem pair.mem_gray_q]
      rw [listVector_apply, listVector_apply, hidx]
      simp [coordUnit, hjr, Hju]

def baseRest (D : ℕ) (r u : Fin D) : List (Fin D) :=
  ((List.finRange D).erase r).erase u

lemma baseRest_perm {r u : Fin D} (hru : r ≠ u) :
    (r :: u :: baseRest D r u).Perm (List.finRange D) := by
  have hr : r ∈ List.finRange D := List.mem_finRange r
  have hu : u ∈ (List.finRange D).erase r :=
    (List.mem_erase_of_ne hru.symm).mpr (List.mem_finRange u)
  exact ((List.perm_cons_erase hr).trans
    (List.Perm.cons r (List.perm_cons_erase hu))).symm

def graySwapPairOfRest {r u : Fin D} (hru : r ≠ u) (rest : List (Fin D))
    (h : rest.Perm (baseRest D r u)) : GraySwapPair D r u where
  rest := rest
  perm := (List.Perm.cons r (List.Perm.cons u h)).trans (baseRest_perm hru)

def restSwapA (s t : Fin D) (rest : List (Fin D)) : List (Fin D) :=
  s :: t :: rest

def restSwapB (s t : Fin D) (rest : List (Fin D)) : List (Fin D) :=
  t :: s :: rest

lemma restSwapA_perm {R : List (Fin D)} {s t : Fin D}
    (hs : s ∈ R) (ht : t ∈ R.erase s) : (restSwapA s t (R.erase s |>.erase t)).Perm R := by
  exact ((List.perm_cons_erase hs).trans
    (List.Perm.cons s (List.perm_cons_erase ht))).symm

lemma restSwapB_perm {R : List (Fin D)} {s t : Fin D}
    (hs : s ∈ R) (ht : t ∈ R.erase s) : (restSwapB s t (R.erase s |>.erase t)).Perm R :=
  (List.Perm.swap s t (R.erase s |>.erase t)).trans (restSwapA_perm hs ht)

lemma restSwapA_ne_restSwapB {s t : Fin D} (hst : s ≠ t) (rest : List (Fin D)) :
    restSwapA s t rest ≠ restSwapB s t rest := by
  intro h
  have hh := congrArg (fun l ↦ l.head?) h
  simp [restSwapA, restSwapB] at hh
  exact hst hh

lemma exists_two_mem_baseRest (D : ℕ) (hD : 4 ≤ D) {r u : Fin D} (hru : r ≠ u) :
    ∃ s t : Fin D, s ∈ baseRest D r u ∧ t ∈ (baseRest D r u).erase s ∧ s ≠ t := by
  let R := baseRest D r u
  have hRnodup : R.Nodup := by
    exact ((List.nodup_finRange D).erase r).erase u
  have hu : u ∈ (List.finRange D).erase r :=
    (List.mem_erase_of_ne hru.symm).mpr (List.mem_finRange u)
  have hRlen : 2 ≤ R.length := by
    simp [R, baseRest, List.mem_finRange, hu]
    omega
  let s := R[0]'(by omega)
  let t := R[1]'(by omega)
  have hs : s ∈ R := List.getElem_mem (by omega)
  have ht0 : t ∈ R := List.getElem_mem (by omega)
  have hst : s ≠ t := by
    intro h
    have hi := (hRnodup.getElem_inj_iff).mp h
    omega
  exact ⟨s, t, hs, (List.mem_erase_of_ne hst.symm).mpr ht0, hst⟩

lemma exists_surviving_graySwapPair_unit (D : ℕ) (hD : 4 ≤ D) {r u : Fin D} (hru : r ≠ u) :
    ∃ pair : GraySwapPair D r u,
      pair.p ∈ deletedGrayVectors D ∧ pair.q ∈ deletedGrayVectors D := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_two_mem_baseRest D hD hru
  let R₀ := (baseRest D r u).erase s |>.erase t
  let pair₁ := graySwapPairOfRest hru (restSwapA s t R₀) (restSwapA_perm hs ht)
  let pair₂ := graySwapPairOfRest hru (restSwapB s t R₀) (restSwapB_perm hs ht)
  have hrest : pair₁.rest ≠ pair₂.rest := restSwapA_ne_restSwapB hst R₀
  have hdisj := GraySwapPair.disjoint hru pair₁ pair₂ hrest
  have hk : 1 < (grayVectors D).length := by
    rw [length_grayVectors]
    have hfac : 24 ≤ D.factorial := by
      simpa [Nat.factorial] using (Nat.factorial_le hD)
    omega
  rcases exists_surviving_graySwapPair pair₁ pair₂ hdisj hk with h | h
  · exact ⟨pair₁, h⟩
  · exact ⟨pair₂, h⟩

lemma modVec_sub (x y : Fin D → ℤ) :
    modVec (2 * D + 1) (x - y) = modVec (2 * D + 1) x - modVec (2 * D + 1) y := by
  funext j
  simp [modVec]

lemma modVec_mem_deletedModGraySet {v : Fin D → ℤ} (hv : v ∈ deletedGrayVectors D) :
    modVec (2 * D + 1) v ∈ deletedModGraySet D := by
  obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hv
  rw [deletedModGraySet, List.mem_toFinset, modGrayVectors, List.mem_map]
  refine ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
  simpa [cycleVec_eq_getElem] using congrArg (modVec (2 * D + 1)) hieq

lemma exists_surviving_mod_unit_difference (D : ℕ) (hD : 4 ≤ D) {r u : Fin D} (hru : r ≠ u) :
    ∃ p q : Fin D → ZMod (2 * D + 1),
      p ∈ deletedModGraySet D ∧ q ∈ deletedModGraySet D ∧
        p - q = modVec (2 * D + 1) (coordUnit u) - modVec (2 * D + 1) (coordUnit r) := by
  obtain ⟨pair, hp, hq⟩ := exists_surviving_graySwapPair_unit D hD hru
  refine ⟨modVec (2 * D + 1) pair.p, modVec (2 * D + 1) pair.q,
    modVec_mem_deletedModGraySet hp, modVec_mem_deletedModGraySet hq, ?_⟩
  calc
    modVec (2 * D + 1) pair.p - modVec (2 * D + 1) pair.q =
        modVec (2 * D + 1) (pair.p - pair.q) := (modVec_sub _ _).symm
    _ = modVec (2 * D + 1) (coordUnit u - coordUnit r) :=
      congrArg (modVec (2 * D + 1)) (pair.sub_eq hru)
    _ = modVec (2 * D + 1) (coordUnit u) - modVec (2 * D + 1) (coordUnit r) :=
      modVec_sub _ _

def modCoordUnit (r : Fin D) : Fin D → ZMod (2 * D + 1) :=
  modVec (2 * D + 1) (coordUnit r)

lemma modCoordUnit_apply (r j : Fin D) :
    modCoordUnit r j = if j = r then 1 else 0 := by
  simp [modCoordUnit, modVec, coordUnit]

lemma coordSum_modCoordUnit (r : Fin D) : coordSum (modCoordUnit r) = 1 := by
  simp [coordSum, modCoordUnit_apply]

lemma val_nsmul_zmod (M : ℕ) [NeZero M] (a b : ZMod M) : a.val • b = a * b := by
  simp [nsmul_eq_mul]

lemma modCoordUnit_castSucc_castSucc {n : ℕ} (i j : Fin n) :
    (modCoordUnit (D := n + 1) (Fin.castSucc i)) (Fin.castSucc j) =
      if i = j then 1 else 0 := by
  simp [modCoordUnit_apply, Fin.castSucc_inj, eq_comm]

lemma modCoordUnit_castSucc_last {n : ℕ} (i : Fin n) :
    (modCoordUnit (D := n + 1) (Fin.castSucc i)) (Fin.last n) = 0 := by
  simp [modCoordUnit_apply, Ne.symm (Fin.castSucc_ne_last i)]

lemma modCoordUnit_last_castSucc {n : ℕ} (i : Fin n) :
    (modCoordUnit (D := n + 1) (Fin.last n)) (Fin.castSucc i) = 0 := by
  simp [modCoordUnit_apply, Fin.castSucc_ne_last]

lemma modCoordUnit_last_last {n : ℕ} :
    (modCoordUnit (D := n + 1) (Fin.last n)) (Fin.last n) = 1 := by
  simp [modCoordUnit_apply]

lemma zero_sum_eq_sum_unit_sub (n : ℕ) (x : Fin (n + 1) → ZMod (2 * (n + 1) + 1))
    (hx : coordSum x = 0) :
    x = ∑ i : Fin n, (x (Fin.castSucc i)).val •
      (modCoordUnit (Fin.castSucc i) - modCoordUnit (Fin.last n)) := by
  have hM : NeZero (2 * (n + 1) + 1) := ⟨by omega⟩
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hx' := hx
    unfold coordSum at hx'
    rw [Fin.sum_univ_castSucc] at hx'
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      modCoordUnit_castSucc_last, modCoordUnit_last_last, (@val_nsmul_zmod _ hM),
      zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right hx'
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      modCoordUnit_castSucc_castSucc, modCoordUnit_last_castSucc, sub_zero,
      (@val_nsmul_zmod _ hM), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def grayDiffSet (D : ℕ) : Set (Fin D → ZMod (2 * D + 1)) :=
  {z | ∃ p q : Fin D → ZMod (2 * D + 1),
    p ∈ deletedModGraySet D ∧ q ∈ deletedModGraySet D ∧ z = p - q}

def grayDiffClosure (D : ℕ) : AddSubgroup (Fin D → ZMod (2 * D + 1)) :=
  AddSubgroup.closure (grayDiffSet D)

lemma unit_sub_mem_grayDiffClosure (D : ℕ) (hD : 4 ≤ D) {r u : Fin D} (hru : r ≠ u) :
    modCoordUnit u - modCoordUnit r ∈ grayDiffClosure D := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_surviving_mod_unit_difference D hD hru
  apply AddSubgroup.subset_closure
  exact ⟨p, q, hp, hq, hpq.symm⟩

lemma zero_sum_mem_grayDiffClosure (D : ℕ) (hD : 4 ≤ D)
    (z : Fin D → ZMod (2 * D + 1)) (hz : coordSum z = 0) : z ∈ grayDiffClosure D := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [zero_sum_eq_sum_unit_sub n z hz]
  apply (grayDiffClosure (n + 1)).sum_mem
  intro i hi
  apply (grayDiffClosure (n + 1)).nsmul_mem
  exact unit_sub_mem_grayDiffClosure (n + 1) (by omega) (Ne.symm (Fin.castSucc_ne_last i))

lemma coordSum_of_mem_deletedModGraySet {p : Fin D → ZMod (2 * D + 1)}
    (hp : p ∈ deletedModGraySet D) : coordSum p = permSum D (2 * D + 1) := by
  obtain ⟨i, rfl⟩ := mem_deletedModGraySet_iff.mp hp
  exact coordSum_cycleVec D i

lemma coordSum_of_mem_deletedModCycleSumSet {c : Fin D → ZMod (2 * D + 1)}
    (hc : c ∈ deletedModCycleSumSet D) : coordSum c = 2 * permSum D (2 * D + 1) := by
  obtain ⟨i, rfl⟩ := mem_deletedModCycleSumSet_iff.mp hc
  exact coordSum_cycleSum D i

lemma coordSum_neg (x : Fin D → ZMod (2 * D + 1)) :
    coordSum (-x) = -coordSum x := by
  simp [coordSum]

lemma coordSum_add_eq_zero_of_eq_zero {x z : Fin D → ZMod (2 * D + 1)}
    (hx : coordSum x = 0) (hz : coordSum z = 0) : coordSum (x + z) = 0 := by
  rw [coordSum_add, hx, hz]
  ring

def DiffReach (D : ℕ) (z : Fin D → ZMod (2 * D + 1)) (hz : coordSum z = 0) : Prop :=
  ∀ (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0),
    (s0696Graph D).Reachable (aRoot D x hx)
      (aRoot D (x + z) (coordSum_add_eq_zero_of_eq_zero hx hz))

lemma coordSum_eq_zero_of_mem_grayDiffClosure {z : Fin D → ZMod (2 * D + 1)}
    (hz : z ∈ grayDiffClosure D) : coordSum z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨p, q, hp, hq, rfl⟩ := hz
    rw [coordSum_sub, coordSum_of_mem_deletedModGraySet hp,
      coordSum_of_mem_deletedModGraySet hq]
    ring
  | zero => simp [coordSum]
  | add x y hx hy ihx ihy => rw [coordSum_add, ihx, ihy]; ring
  | neg x hx ih => rw [coordSum_neg, ih]; ring

lemma diffReach_of_mem_grayDiffClosure {z : Fin D → ZMod (2 * D + 1)}
    (hz : z ∈ grayDiffClosure D) : ∀ hsum : coordSum z = 0, DiffReach D z hsum := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    intro hsum x hx
    obtain ⟨p, q, hp, hq, rfl⟩ := hz
    have hy : coordSum (x + p) = permSum D (2 * D + 1) := by
      rw [coordSum_add, hx, coordSum_of_mem_deletedModGraySet hp]
      ring
    have htarget : coordSum (x + (p - q)) = 0 := coordSum_add_eq_zero_of_eq_zero hx hsum
    have hAB : (s0696Graph D).Adj (aRoot D x hx) ⟨.B, x + p, hy⟩ := by
      change ∃ b ∈ deletedModGraySet D, x + p = x + b
      exact ⟨p, hp, rfl⟩
    have hBA : (s0696Graph D).Adj ⟨.B, x + p, hy⟩ (aRoot D (x + (p - q)) htarget) := by
      change ∃ b ∈ deletedModGraySet D, x + p = (x + (p - q)) + b
      refine ⟨q, hq, ?_⟩
      abel_nf
    exact hAB.reachable.trans hBA.reachable
  | zero =>
    intro hsum x hx
    simp
  | add z w hz hw ihz ihw =>
    intro hsum x hx
    have hz0 := coordSum_eq_zero_of_mem_grayDiffClosure hz
    have hw0 := coordSum_eq_zero_of_mem_grayDiffClosure hw
    have h₁ := ihz hz0 x hx
    have h₂ := ihw hw0 (x + z) (coordSum_add_eq_zero_of_eq_zero hx hz0)
    simpa only [add_assoc] using h₁.trans h₂
  | neg z hz ih =>
    intro hsum x hx
    have hz0 := coordSum_eq_zero_of_mem_grayDiffClosure hz
    have hneg0 : coordSum (-z) = 0 := by rw [coordSum_neg, hz0]; ring
    have h := ih hz0 (x + (-z)) (coordSum_add_eq_zero_of_eq_zero hx hneg0)
    simpa [add_assoc] using h.symm

lemma aRoot_reachable_aRoot (D : ℕ) (hD : 4 ≤ D)
    (x y : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0) (hy : coordSum y = 0) :
    (s0696Graph D).Reachable (aRoot D x hx) (aRoot D y hy) := by
  have hzy : coordSum (y - x) = 0 := by rw [coordSum_sub, hx, hy]; ring
  have h := diffReach_of_mem_grayDiffClosure
    (zero_sum_mem_grayDiffClosure D hD (y - x) hzy) hzy x hx
  have hxy : x + (y - x) = y := by abel_nf
  simpa only [hxy] using h

lemma deletedModGraySet_nonempty (D : ℕ) (hD : 3 ≤ D) :
    (deletedModGraySet D).Nonempty := by
  let i : Fin (deletedGrayVectors D).length :=
    ⟨0, by have := three_le_length_deletedGrayVectors D hD; omega⟩
  exact ⟨_, mem_deletedModGraySet_index D i⟩

lemma deletedModCycleSumSet_nonempty (D : ℕ) (hD : 3 ≤ D) :
    (deletedModCycleSumSet D).Nonempty := by
  let i : Fin (deletedGrayVectors D).length :=
    ⟨0, by have := three_le_length_deletedGrayVectors D hD; omega⟩
  exact ⟨_, mem_deletedModCycleSumSet_index D i⟩

lemma exists_aRoot_reachable (D : ℕ) (hD : 4 ≤ D) (v : Vertex D (2 * D + 1)) :
    ∃ (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0),
      (s0696Graph D).Reachable (aRoot D x hx) v := by
  rcases v with ⟨tag, y, hy⟩
  cases tag with
  | A =>
    let hy0 : coordSum y = 0 := by simpa [layerSum] using hy
    have hv : (⟨.A, y, hy⟩ : Vertex D (2 * D + 1)) = aRoot D y hy0 := by
      rw [aRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    refine ⟨y, hy0, ?_⟩
    rw [hv]
  | B =>
    obtain ⟨p, hp⟩ := deletedModGraySet_nonempty D (by omega)
    let hy0 : coordSum y = permSum D (2 * D + 1) := by simpa [layerSum] using hy
    have hA : coordSum (y - p) = 0 := by
      rw [coordSum_sub, hy0, coordSum_of_mem_deletedModGraySet hp]
      ring
    have hadj : (s0696Graph D).Adj (aRoot D (y - p) hA) ⟨.B, y, hy⟩ := by
      change ∃ b ∈ deletedModGraySet D, y = (y - p) + b
      refine ⟨p, hp, ?_⟩
      abel_nf
    exact ⟨y - p, hA, hadj.reachable⟩
  | D =>
    obtain ⟨c, hc⟩ := deletedModCycleSumSet_nonempty D (by omega)
    let hy0 : coordSum y = 2 * permSum D (2 * D + 1) := by simpa [layerSum] using hy
    have hA : coordSum (y - c) = 0 := by
      rw [coordSum_sub, hy0, coordSum_of_mem_deletedModCycleSumSet hc]
      ring
    have hadj : (s0696Graph D).Adj (aRoot D (y - c) hA) ⟨.D, y, hy⟩ := by
      simp only [s0696Graph, tripartiteGraphVec, tripartiteAdjVec, aRoot]
      refine ⟨c, hc, ?_⟩
      abel_nf
    exact ⟨y - c, hA, hadj.reachable⟩

lemma s0696Graph_connected (D : ℕ) (hD : 4 ≤ D) : (s0696Graph D).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro v w
    obtain ⟨x, hx, hxv⟩ := exists_aRoot_reachable D hD v
    obtain ⟨y, hy, hyw⟩ := exists_aRoot_reachable D hD w
    exact hxv.symm.trans ((aRoot_reachable_aRoot D hD x y hx hy).trans hyw)
  · exact ⟨⟨.A, 0, by simp [coordSum, layerSum]⟩⟩

end

end KiwiLean.S0696
