module

public import KiwiLean.S0696.Inverse
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

def deletedGrayVectors (D : ℕ) : List (Fin D → ℤ) :=
  (grayVectors D).eraseIdx 1

def GrayMove (b c : Fin D → ℤ) : Prop :=
  NormalSwap b c ∨ SkipCycle b c

def CyclicGrayMove (l : List (Fin D → ℤ)) : Prop :=
  ∃ a b, l.getLast? = some a ∧ l.head? = some b ∧ GrayMove a b

lemma grayMove_unique_sum {p q b c : Fin D → ℤ}
    (hp : ∃ σ, p = permVec σ) (hq : ∃ σ, q = permVec σ)
    (hb : ∃ σ, b = permVec σ) (hc : ∃ σ, c = permVec σ)
    (h : GrayMove b c) (hsum : p + q = b + c) :
    (p = b ∧ q = c) ∨ (p = c ∧ q = b) := by
  rcases h with h | h
  · exact unique_sum_of_normalSwap hp hq hb hc h hsum
  · exact unique_sum_of_skipCycle hp hq hb hc h hsum

def cycleVec {α : Type*} (l : List α) (i : Fin l.length) : α := l.get i

def next {d : ℕ} (i : Fin d) : Fin d :=
  if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

lemma next_next_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : next (next i) ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [next] at hval
  split_ifs at hval <;> simp at * <;> try omega
  have hi : i.val = 0 := hval.symm
  simp [hi] at *
  omega

def cycleSum (l : List (Fin D → ℤ)) (i : Fin l.length) : Fin D → ℤ :=
  cycleVec l i + cycleVec l (next i)

def cycleSums (l : List (Fin D → ℤ)) : List (Fin D → ℤ) :=
  (List.finRange l.length).map (cycleSum l)

lemma deletedGrayVectors_spec (D : ℕ) (hd : 3 ≤ D) :
    ∃ (v0 v1 v2 : Fin D → ℤ) (rest : List (Fin D → ℤ)),
      grayVectors D = v0 :: v1 :: v2 :: rest ∧
      deletedGrayVectors D = v0 :: v2 :: rest ∧
      NormalSwap v0 v1 ∧ NormalSwap v1 v2 ∧ SkipCycle v0 v2 := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 3 := ⟨D - 3, by omega⟩
  let pre : List (Fin (n + 3)) := (List.finRange n).map (Fin.succ ∘ Fin.succ ∘ Fin.succ)
  have hfin : List.finRange (n + 3) = 0 :: 1 :: 2 :: pre := by
    simp [pre, List.finRange_succ, Function.comp_def]
  let l0 : List (Fin (n + 3)) := pre.reverse ++ 2 :: 1 :: 0 :: []
  let l1 : List (Fin (n + 3)) := pre.reverse ++ 2 :: 0 :: 1 :: []
  let l2 : List (Fin (n + 3)) := pre.reverse ++ 0 :: 2 :: 1 :: []
  have htake := take_three_gray_cons (0 : Fin (n + 3)) 1 2 pre
  rw [← hfin] at htake
  change (gray (List.finRange (n + 3))).take 3 = [l0, l1, l2] at htake
  have hlists : gray (List.finRange (n + 3)) =
      l0 :: l1 :: l2 :: (gray (List.finRange (n + 3))).drop 3 := by
    calc
      gray (List.finRange (n + 3)) = (gray (List.finRange (n + 3))).take 3 ++
          (gray (List.finRange (n + 3))).drop 3 := (List.take_append_drop _ _).symm
      _ = _ := by rw [htake]; rfl
  have hl0 : l0 ∈ gray (List.finRange (n + 3)) := by rw [hlists]; simp
  have hl1 : l1 ∈ gray (List.finRange (n + 3)) := by rw [hlists]; simp
  have hl2 : l2 ∈ gray (List.finRange (n + 3)) := by rw [hlists]; simp
  have hmoves0 := doubleAdjSwap_skipCycle
    (nodup_of_mem_gray_finRange hl0) (nodup_of_mem_gray_finRange hl1)
    (nodup_of_mem_gray_finRange hl2)
    (mem_of_mem_gray_finRange hl0) (mem_of_mem_gray_finRange hl1)
    (mem_of_mem_gray_finRange hl2)
    (length_of_mem_gray_finRange hl0) (length_of_mem_gray_finRange hl1)
    (length_of_mem_gray_finRange hl2) rfl rfl rfl
  have hmoves : NormalSwap (vectorOfList l0) (vectorOfList l1) ∧
      NormalSwap (vectorOfList l1) (vectorOfList l2) ∧
      SkipCycle (vectorOfList l0) (vectorOfList l2) := by
    rw [vectorOfList_of_mem hl0, vectorOfList_of_mem hl1, vectorOfList_of_mem hl2]
    exact hmoves0
  have hvectors : grayVectors (n + 3) = vectorOfList l0 :: vectorOfList l1 :: vectorOfList l2 ::
      (grayVectors (n + 3)).drop 3 := by
    calc
      grayVectors (n + 3) = (gray (List.finRange (n + 3))).map vectorOfList := rfl
      _ = (l0 :: l1 :: l2 :: (gray (List.finRange (n + 3))).drop 3).map vectorOfList :=
        congrArg (List.map vectorOfList) hlists
      _ = _ := by simp only [List.map_cons, List.map_drop, grayVectors]
  have hdelete : deletedGrayVectors (n + 3) = vectorOfList l0 :: vectorOfList l2 ::
      (grayVectors (n + 3)).drop 3 := by
    rw [deletedGrayVectors, hvectors]
    rfl
  exact ⟨vectorOfList l0, vectorOfList l1, vectorOfList l2, (grayVectors (n + 3)).drop 3,
    hvectors, hdelete, hmoves.1, hmoves.2.1, hmoves.2.2⟩

lemma adjChain_imp {R S : α → α → Prop} {l : List α} (h : AdjChain R l)
    (himp : ∀ a b, R a b → S a b) : AdjChain S l := by
  induction h with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons hab hchain ih => exact .cons (himp _ _ hab) ih

lemma adjChain_deletedGrayVectors (D : ℕ) (hd : 3 ≤ D) :
    AdjChain GrayMove (deletedGrayVectors D) := by
  obtain ⟨v0, v1, v2, rest, horig, hdel, h01, h12, hskip⟩ := deletedGrayVectors_spec D hd
  rw [hdel]
  apply AdjChain.cons (R := GrayMove) (Or.inr hskip)
  have hchain := adjChain_grayVectors D
  rw [horig] at hchain
  cases hchain with
  | cons m01 htail =>
    cases htail with
    | cons m12 hrest => exact adjChain_imp hrest (fun _ _ h ↦ Or.inl h)

lemma nodup_deletedGrayVectors (D : ℕ) : (deletedGrayVectors D).Nodup := by
  exact (nodup_grayVectors D).eraseIdx 1

lemma length_deletedGrayVectors (D : ℕ) (hd : 3 ≤ D) :
    (deletedGrayVectors D).length = D.factorial - 1 := by
  have hlen : 1 < (grayVectors D).length := by
    rw [length_grayVectors]
    have h := Nat.factorial_le (show 2 ≤ D by omega)
    simp only [Nat.factorial_two] at h
    omega
  rw [deletedGrayVectors, List.length_eraseIdx_of_lt hlen, length_grayVectors]

lemma cyclicGrayMove_deletedGrayVectors (D : ℕ) (hd : 3 ≤ D) :
    CyclicGrayMove (deletedGrayVectors D) := by
  obtain ⟨v0, v1, v2, rest, horig, hdel, h01, h12, hskip⟩ := deletedGrayVectors_spec D hd
  obtain ⟨a, b, ha, hb, hab⟩ := cyclicNormalSwap_grayVectors D (by omega)
  have hb0 : v0 = b := by simpa [horig] using hb
  subst b
  have haDel : (deletedGrayVectors D).getLast? = some a := by
    rw [hdel]
    cases rest with
    | nil =>
      rw [horig] at ha
      simpa using ha
    | cons r rs =>
      rw [horig] at ha
      simpa [List.getLast?_cons_of_ne_nil] using ha
  have hbDel : (deletedGrayVectors D).head? = some v0 := by rw [hdel]; rfl
  exact ⟨a, v0, haDel, hbDel, Or.inl hab⟩

lemma exists_permVec_of_mem_grayVectors {v : Fin D → ℤ} (h : v ∈ grayVectors D) :
    ∃ σ, v = permVec σ := by
  rw [grayVectors, List.mem_map] at h
  obtain ⟨l, hl, rfl⟩ := h
  rw [vectorOfList_of_mem hl]
  exact exists_listVector l (nodup_of_mem_gray_finRange hl) (mem_of_mem_gray_finRange hl)
    (length_of_mem_gray_finRange hl)

lemma exists_permVec_cycleVec (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    ∃ σ, cycleVec (deletedGrayVectors D) i = permVec σ := by
  apply exists_permVec_of_mem_grayVectors (D := D)
  apply List.mem_of_mem_eraseIdx (l := grayVectors D) (i := 1)
  exact List.get_mem _ _

lemma cycleVec_injective {α : Type*} {l : List α} (nd : l.Nodup) :
    Function.Injective (cycleVec l) := by
  intro i j h
  exact (nd.get_inj_iff).mp h

lemma cycleVec_eq_getElem {α : Type*} {l : List α} (i : Fin l.length) :
    cycleVec l i = l[i.val] := by
  exact List.get_eq_getElem

lemma next_eq_of_lt {d : ℕ} {i : Fin d} (h : i.val + 1 < d) :
    next i = ⟨i.val + 1, h⟩ := by
  simp [next, h]

lemma next_eq_zero_of_not_lt {d : ℕ} {i : Fin d} (h : ¬i.val + 1 < d) :
    next i = ⟨0, by have := i.isLt; omega⟩ := by
  apply Fin.ext
  simp [next, h]

lemma grayMove_cycleVec (D : ℕ) (hd : 3 ≤ D) (i : Fin (deletedGrayVectors D).length) :
    GrayMove (cycleVec (deletedGrayVectors D) i)
      (cycleVec (deletedGrayVectors D) (next i)) := by
  by_cases hi : i.val + 1 < (deletedGrayVectors D).length
  · have hrel := adjChain_getElem (adjChain_deletedGrayVectors D hd) i.val hi
    have hn := next_eq_of_lt hi
    rw [hn]
    simpa [cycleVec_eq_getElem] using hrel
  · have hlast : i.val + 1 = (deletedGrayVectors D).length := by have := i.isLt; omega
    have hiLast : i = ⟨(deletedGrayVectors D).length - 1, by omega⟩ := by
      apply Fin.ext
      change i.val = (deletedGrayVectors D).length - 1
      omega
    have hn : next (⟨(deletedGrayVectors D).length - 1, by omega⟩ : Fin (deletedGrayVectors D).length) =
        ⟨0, by omega⟩ := by
      apply next_eq_zero_of_not_lt
      change ¬(deletedGrayVectors D).length - 1 + 1 < (deletedGrayVectors D).length
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := cyclicGrayMove_deletedGrayVectors D hd
    have ha' : cycleVec (deletedGrayVectors D)
        ⟨(deletedGrayVectors D).length - 1, by omega⟩ = a := by
      have h := ha
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      simpa [cycleVec_eq_getElem] using h
    have hb' : cycleVec (deletedGrayVectors D) ⟨0, by omega⟩ = b := by
      have h := hb
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      simpa [cycleVec_eq_getElem] using h
    simpa [hiLast, hn, ha', hb'] using hab

lemma cycleSum_unique (D : ℕ) (hd : 3 ≤ D) (i : Fin (deletedGrayVectors D).length)
    (p q : Fin D → ℤ) (hp : ∃ σ, p = permVec σ) (hq : ∃ σ, q = permVec σ)
    (hsum : p + q = cycleSum (deletedGrayVectors D) i) :
    (p = cycleVec (deletedGrayVectors D) i ∧ q = cycleVec (deletedGrayVectors D) (next i)) ∨
    (p = cycleVec (deletedGrayVectors D) (next i) ∧ q = cycleVec (deletedGrayVectors D) i) := by
  exact grayMove_unique_sum hp hq (exists_permVec_cycleVec D i) (exists_permVec_cycleVec D (next i))
    (grayMove_cycleVec D hd i) hsum

lemma cycleSum_injective (D : ℕ) (hd : 3 ≤ D) :
    Function.Injective (cycleSum (deletedGrayVectors D)) := by
  intro i j hij
  have hu := grayMove_unique_sum (exists_permVec_cycleVec D i)
    (exists_permVec_cycleVec D (next i)) (exists_permVec_cycleVec D j)
    (exists_permVec_cycleVec D (next j)) (grayMove_cycleVec D hd j) hij
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cycleVec_injective (nodup_deletedGrayVectors D) h1
  · have hi : i = next j := cycleVec_injective (nodup_deletedGrayVectors D) h1
    have hj : next i = j := cycleVec_injective (nodup_deletedGrayVectors D) h2
    have htwo : next (next j) = j := by rw [← hi]; exact hj
    have hlen : 3 ≤ (deletedGrayVectors D).length := by
      rw [length_deletedGrayVectors D hd]
      have hfac : 6 ≤ D.factorial := by
        simpa [Nat.factorial] using (Nat.factorial_le hd)
      omega
    exact (next_next_ne_self hlen j htwo).elim

lemma nodup_cycleSums (D : ℕ) (hd : 3 ≤ D) : (cycleSums (deletedGrayVectors D)).Nodup := by
  exact (List.nodup_finRange _).map (cycleSum_injective D hd)

lemma length_cycleSums (D : ℕ) (hd : 3 ≤ D) :
    (cycleSums (deletedGrayVectors D)).length = D.factorial - 1 := by
  rw [cycleSums, List.length_map, List.length_finRange, length_deletedGrayVectors D hd]

def deletedCycleSumSet (D : ℕ) : Finset (Fin D → ℤ) :=
  (cycleSums (deletedGrayVectors D)).toFinset

lemma card_deletedCycleSumSet (D : ℕ) (hd : 3 ≤ D) :
    (deletedCycleSumSet D).card = D.factorial - 1 := by
  rw [deletedCycleSumSet, List.toFinset_card_of_nodup (nodup_cycleSums D hd), length_cycleSums D hd]

lemma odd_length_deletedGrayVectors (D : ℕ) (hd : 3 ≤ D) :
    ∃ k, (deletedGrayVectors D).length = 2 * k + 1 := by
  have hdvd : 2 ∣ D.factorial := by
    have h := Nat.factorial_dvd_factorial (show 2 ≤ D by omega)
    simpa using h
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    have hzero : D.factorial = 0 := by simpa [hk0] using hk
    have hp := Nat.factorial_pos D
    omega
  refine ⟨k - 1, ?_⟩
  rw [length_deletedGrayVectors D hd, hk]
  omega

lemma modVec_permVec_eq_iff (σ τ : Equiv.Perm (Fin D)) :
    modVec (2 * D + 1) (permVec σ) = modVec (2 * D + 1) (permVec τ) ↔
      permVec σ = permVec τ := by
  apply modVec_eq_iff_of_abs_lt
  intro j
  have hσ := permVec_bounds σ j
  have hτ := permVec_bounds τ j
  rw [abs_lt]
  constructor <;> omega

lemma modVec_cycleVec_eq_iff (D : ℕ) (i j : Fin (deletedGrayVectors D).length) :
    modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) ↔
    cycleVec (deletedGrayVectors D) i = cycleVec (deletedGrayVectors D) j := by
  obtain ⟨σ, hσ⟩ := exists_permVec_cycleVec D i
  obtain ⟨τ, hτ⟩ := exists_permVec_cycleVec D j
  rw [hσ, hτ]
  exact modVec_permVec_eq_iff σ τ

lemma modCycleVec_injective (D : ℕ) :
    Function.Injective (fun i ↦ modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) := by
  intro i j h
  apply cycleVec_injective (nodup_deletedGrayVectors D)
  exact (modVec_cycleVec_eq_iff D i j).mp h

lemma modVec_cycleSum_eq_iff (D : ℕ) (i j : Fin (deletedGrayVectors D).length) :
    modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i) =
      modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) ↔
    cycleSum (deletedGrayVectors D) i = cycleSum (deletedGrayVectors D) j := by
  obtain ⟨a, ha⟩ := exists_permVec_cycleVec D i
  obtain ⟨b, hb⟩ := exists_permVec_cycleVec D (next i)
  obtain ⟨c, hc⟩ := exists_permVec_cycleVec D j
  obtain ⟨d, hd⟩ := exists_permVec_cycleVec D (next j)
  simp only [cycleSum, ha, hb, hc, hd]
  exact modVec_permVec_add_eq_iff a b c d

lemma modCycleSum_injective (D : ℕ) (hd : 3 ≤ D) :
    Function.Injective (fun i ↦ modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i)) := by
  intro i j h
  apply cycleSum_injective D hd
  exact (modVec_cycleSum_eq_iff D i j).mp h

def modGrayVectors (D : ℕ) : List (Fin D → ZMod (2 * D + 1)) :=
  (List.finRange (deletedGrayVectors D).length).map
    (fun i ↦ modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i))

def modCycleSums (D : ℕ) : List (Fin D → ZMod (2 * D + 1)) :=
  (List.finRange (deletedGrayVectors D).length).map
    (fun i ↦ modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i))

lemma nodup_modGrayVectors (D : ℕ) : (modGrayVectors D).Nodup := by
  exact (List.nodup_finRange _).map (modCycleVec_injective D)

lemma nodup_modCycleSums (D : ℕ) (hd : 3 ≤ D) : (modCycleSums D).Nodup := by
  exact (List.nodup_finRange _).map (modCycleSum_injective D hd)

lemma length_modGrayVectors (D : ℕ) (hd : 3 ≤ D) :
    (modGrayVectors D).length = D.factorial - 1 := by
  rw [modGrayVectors, List.length_map, List.length_finRange, length_deletedGrayVectors D hd]

lemma length_modCycleSums (D : ℕ) (hd : 3 ≤ D) :
    (modCycleSums D).length = D.factorial - 1 := by
  rw [modCycleSums, List.length_map, List.length_finRange, length_deletedGrayVectors D hd]

def deletedModGraySet (D : ℕ) : Finset (Fin D → ZMod (2 * D + 1)) :=
  (modGrayVectors D).toFinset

def deletedModCycleSumSet (D : ℕ) : Finset (Fin D → ZMod (2 * D + 1)) :=
  (modCycleSums D).toFinset

lemma card_deletedModGraySet (D : ℕ) (hd : 3 ≤ D) :
    (deletedModGraySet D).card = D.factorial - 1 := by
  rw [deletedModGraySet, List.toFinset_card_of_nodup (nodup_modGrayVectors D),
    length_modGrayVectors D hd]

lemma card_deletedModCycleSumSet (D : ℕ) (hd : 3 ≤ D) :
    (deletedModCycleSumSet D).card = D.factorial - 1 := by
  rw [deletedModCycleSumSet, List.toFinset_card_of_nodup (nodup_modCycleSums D hd),
    length_modCycleSums D hd]

lemma modCycleSum_unique (D : ℕ) (hd : 3 ≤ D) (i : Fin (deletedGrayVectors D).length)
    (p q : Fin D → ZMod (2 * D + 1))
    (hp : ∃ σ, p = permVecMod (2 * D + 1) σ) (hq : ∃ σ, q = permVecMod (2 * D + 1) σ)
    (hsum : p + q = modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i)) :
    (p = modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) ∧
      q = modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next i))) ∨
    (p = modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next i)) ∧
      q = modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) := by
  obtain ⟨σ, rfl⟩ := hp
  obtain ⟨τ, rfl⟩ := hq
  obtain ⟨a, ha⟩ := exists_permVec_cycleVec D i
  obtain ⟨b, hb⟩ := exists_permVec_cycleVec D (next i)
  have hsum' : permVecMod (2 * D + 1) σ + permVecMod (2 * D + 1) τ =
      permVecMod (2 * D + 1) a + permVecMod (2 * D + 1) b := by
    simpa [permVecMod, cycleSum, modVec_add, ha, hb] using hsum
  have hint := (permVecMod_add_eq_iff σ τ a b).mp hsum'
  have hint' : permVec σ + permVec τ = cycleSum (deletedGrayVectors D) i := by
    simpa [cycleSum, ha, hb] using hint
  have hu := cycleSum_unique D hd i (permVec σ) (permVec τ) ⟨σ, rfl⟩ ⟨τ, rfl⟩ hint'
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg (modVec (2 * D + 1)) h1, congrArg (modVec (2 * D + 1)) h2⟩
  · exact Or.inr ⟨congrArg (modVec (2 * D + 1)) h1, congrArg (modVec (2 * D + 1)) h2⟩

end

end KiwiLean.S0696
