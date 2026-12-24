module

public import KiwiLean.S0696.DLinks
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Tactic.Abel

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

def BLinkGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj
    | .inl i, .inr j => next i = j ∨ next j = i
    | .inr j, .inl i => next i = j ∨ next j = i
    | _, _ => False
  symm := ⟨by
    intro v w h
    cases v <;> cases w <;> simp_all [or_comm]⟩
  loopless := ⟨by
    intro v h
    cases v <;> simp at h⟩

def linkIndex {d : ℕ} : Fin d ⊕ Fin d → Fin d
  | .inl i => i
  | .inr i => i

def linkSwap {d : ℕ} : Fin d ⊕ Fin d → Fin d ⊕ Fin d
  | .inl i => .inr i
  | .inr i => .inl i

def bLinkSeq (d : ℕ) (i : Fin d) : Fin d ⊕ Fin d :=
  if i.val % 2 = 0 then .inl i else .inr i

def bLinkRound (d : ℕ) : List (Fin d ⊕ Fin d) :=
  List.ofFn (bLinkSeq d)

def bLinkList (d : ℕ) : List (Fin d ⊕ Fin d) :=
  bLinkRound d ++ (bLinkRound d).map linkSwap

lemma linkIndex_bLinkSeq (d : ℕ) (i : Fin d) : linkIndex (bLinkSeq d i) = i := by
  by_cases hi : i.val % 2 = 0 <;> simp [bLinkSeq, linkIndex, hi]

lemma linkIndex_swap {d : ℕ} (v : Fin d ⊕ Fin d) : linkIndex (linkSwap v) = linkIndex v := by
  cases v <;> rfl

lemma linkSwap_injective {d : ℕ} : Function.Injective (@linkSwap d) := by
  intro v w h
  cases v <;> cases w <;> simp_all [linkSwap]

lemma bLinkGraph_adj_swap {d : ℕ} (v w : Fin d ⊕ Fin d) :
    (BLinkGraph d).Adj (linkSwap v) (linkSwap w) ↔ (BLinkGraph d).Adj v w := by
  cases v <;> cases w <;> simp [BLinkGraph, linkSwap, or_comm]

lemma nodup_bLinkRound (d : ℕ) : (bLinkRound d).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  have hi := congrArg linkIndex h
  rwa [linkIndex_bLinkSeq, linkIndex_bLinkSeq] at hi

lemma nodup_bLinkList (d : ℕ) : (bLinkList d).Nodup := by
  rw [bLinkList, List.nodup_append]
  refine ⟨nodup_bLinkRound d, (nodup_bLinkRound d).map linkSwap_injective, ?_⟩
  intro a ha b hb hab
  rw [bLinkRound, List.mem_ofFn] at ha
  rw [List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  rw [bLinkRound, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hc
  have hij : i = j := by
    have hi := congrArg linkIndex hab
    rwa [linkIndex_bLinkSeq, linkIndex_swap, linkIndex_bLinkSeq] at hi
  subst j
  by_cases hi : i.val % 2 = 0 <;> simp [bLinkSeq, linkSwap, hi] at hab

lemma isChain_bLinkRound (d : ℕ) : (bLinkRound d).IsChain (BLinkGraph d).Adj := by
  rw [bLinkRound, List.isChain_ofFn]
  intro i hi
  by_cases hi0 : i % 2 = 0
  · have hi1 : (i + 1) % 2 ≠ 0 := by omega
    simp [bLinkSeq, hi0, hi1]
    exact Or.inl (next_eq_of_lt hi)
  · have hi1 : (i + 1) % 2 = 0 := by omega
    simp [bLinkSeq, hi0, hi1]
    exact Or.inr (next_eq_of_lt hi)

lemma isChain_map_bLinkRound (d : ℕ) :
    ((bLinkRound d).map linkSwap).IsChain (BLinkGraph d).Adj := by
  rw [List.isChain_map]
  apply List.IsChain.imp _ (isChain_bLinkRound d)
  intro a b hab
  exact (bLinkGraph_adj_swap a b).mpr hab

lemma head?_bLinkRound (d : ℕ) (hd : 0 < d) :
    (bLinkRound d).head? = some (Sum.inl ⟨0, hd⟩) := by
  rw [bLinkRound, List.head?_eq_some_head (by simp [hd.ne']), List.head_ofFn]
  simp [bLinkSeq]

lemma getLast?_bLinkRound (d : ℕ) (hd : 0 < d) :
    (bLinkRound d).getLast? = some (bLinkSeq d ⟨d - 1, by omega⟩) := by
  rw [bLinkRound, List.getLast?_eq_some_getLast (by simp [hd.ne']), List.getLast_ofFn]

lemma getLast?_bLinkList (d : ℕ) (hd : 0 < d) :
    (bLinkList d).getLast? = some (linkSwap (bLinkSeq d ⟨d - 1, by omega⟩)) := by
  rw [bLinkList, List.getLast?_append, List.getLast?_map, getLast?_bLinkRound d hd]
  simp

lemma head_bLinkList (d : ℕ) (hd : 0 < d) (hne : bLinkList d ≠ []) :
    (bLinkList d).head hne = Sum.inl ⟨0, hd⟩ := by
  have h : (bLinkList d).head? = some (Sum.inl ⟨0, hd⟩) := by
    rw [bLinkList, List.head?_append, head?_bLinkRound d hd]
    simp
  rw [List.head?_eq_some_head hne] at h
  exact Option.some.inj h

lemma bLinkSeq_last_of_odd (d : ℕ) (hd : 0 < d) (hodd : Odd d) :
    bLinkSeq d ⟨d - 1, by omega⟩ = Sum.inl ⟨d - 1, by omega⟩ := by
  have hpar : (d - 1) % 2 = 0 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  simp [bLinkSeq, hpar]

lemma next_pred (d : ℕ) (hd : 0 < d) :
    next ⟨d - 1, by omega⟩ = ⟨0, hd⟩ := by
  apply next_eq_zero_of_not_lt
  change ¬d - 1 + 1 < d
  omega

lemma isChain_bLinkList (d : ℕ) (hd : 0 < d) (hodd : Odd d) :
    (bLinkList d).IsChain (BLinkGraph d).Adj := by
  apply List.IsChain.append (isChain_bLinkRound d) (isChain_map_bLinkRound d)
  intro x hx y hy
  rw [Option.mem_def] at hx hy
  rw [getLast?_bLinkRound d hd] at hx
  rw [List.head?_map, head?_bLinkRound d hd] at hy
  simp only [Option.map_some] at hy
  have hx' := Option.some.inj hx
  have hy' := Option.some.inj hy
  subst x
  subst y
  rw [bLinkSeq_last_of_odd d hd hodd]
  exact Or.inl (next_pred d hd)

def bLinkClosedList (d : ℕ) (hd : 3 ≤ d) : List (Fin d ⊕ Fin d) :=
  bLinkList d ++ [Sum.inl ⟨0, by omega⟩]

lemma bLinkClosedList_ne_nil (d : ℕ) (hd : 3 ≤ d) : bLinkClosedList d hd ≠ [] := by
  simp [bLinkClosedList]

lemma isChain_bLinkClosedList (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (bLinkClosedList d hd).IsChain (BLinkGraph d).Adj := by
  apply List.IsChain.append (isChain_bLinkList d (by omega) hodd) (List.isChain_singleton _)
  intro x hx y hy
  rw [Option.mem_def] at hx hy
  rw [getLast?_bLinkList d (by omega)] at hx
  simp only [List.head?_cons] at hy
  have hx' := Option.some.inj hx
  have hy' := Option.some.inj hy
  subst x
  subst y
  rw [bLinkSeq_last_of_odd d (by omega) hodd]
  exact Or.inr (next_pred d (by omega))

def bLinkWalk (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (BLinkGraph d).Walk (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) := by
  have hne : bLinkList d ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp [bLinkList, bLinkRound] at hl
    omega
  apply SimpleGraph.Walk.copy
    (SimpleGraph.Walk.ofSupport (bLinkClosedList d hd) (bLinkClosedList_ne_nil d hd)
      (isChain_bLinkClosedList d hd hodd))
  · simpa only [bLinkClosedList, List.head_append_of_ne_nil hne] using
      head_bLinkList d (by omega) hne
  · simp [bLinkClosedList]

lemma length_bLinkWalk (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (bLinkWalk d hd hodd).length = 2 * d := by
  rw [bLinkWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  simp [bLinkClosedList, bLinkList, bLinkRound, Nat.two_mul]

lemma bLinkWalk_isCycle (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (bLinkWalk d hd hodd).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  have hpnot : ¬(bLinkWalk d hd hodd).Nil :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by rw [length_bLinkWalk]; omega)
  constructor
  · apply SimpleGraph.Walk.IsPath.mk'
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ hpnot]
    have hsupport : (bLinkWalk d hd hodd).support = bLinkClosedList d hd := by
      rw [bLinkWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    rw [hsupport]
    have hne : bLinkList d ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp [bLinkList, bLinkRound] at hl
      omega
    have hclosed : bLinkClosedList d hd = bLinkList d ++ [(bLinkList d).head hne] := by
      rw [bLinkClosedList, head_bLinkList d (by omega) hne]
    rw [hclosed]
    exact nodup_tail_append_head _ (nodup_bLinkList d) hne
  · rw [length_bLinkWalk]
    omega

lemma bLinkWalk_isHamiltonianCycle (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (bLinkWalk d hd hodd).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨bLinkWalk_isCycle d hd hodd, ?_⟩
  rw [length_bLinkWalk]
  simp [Nat.two_mul]

lemma bLinkGraph_connected (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (BLinkGraph d).Connected :=
  (bLinkWalk_isHamiltonianCycle d hd hodd).connected

lemma neighborSet_bLinkGraph_inl {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (BLinkGraph d).neighborSet (Sum.inl i) =
      ({Sum.inr (next i), Sum.inr (cycPrev i)} : Set (Fin d ⊕ Fin d)) := by
  ext v
  cases v with
  | inl j => simp [BLinkGraph, SimpleGraph.mem_neighborSet]
  | inr j =>
      change (next i = j ∨ next j = i) ↔
        (Sum.inr j = Sum.inr (next i) ∨ Sum.inr j = Sum.inr (cycPrev i))
      simp only [Sum.inr.injEq]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · have hj := congrArg cycPrev h
          rw [cycPrev_next hd j] at hj
          exact Or.inr hj
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, next_cycPrev hd])

lemma neighborSet_bLinkGraph_inr {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (BLinkGraph d).neighborSet (Sum.inr i) =
      ({Sum.inl (cycPrev i), Sum.inl (next i)} : Set (Fin d ⊕ Fin d)) := by
  ext v
  cases v with
  | inl j =>
      change (next j = i ∨ next i = j) ↔
        (Sum.inl j = Sum.inl (cycPrev i) ∨ Sum.inl j = Sum.inl (next i))
      simp only [Sum.inl.injEq]
      constructor
      · rintro (h | h)
        · have hj := congrArg cycPrev h
          rw [cycPrev_next hd j] at hj
          exact Or.inl hj
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl (by rw [h, next_cycPrev hd])
        · exact Or.inr h.symm
  | inr j => simp [BLinkGraph, SimpleGraph.mem_neighborSet]

lemma isCycles_bLinkGraph {d : ℕ} (hd : 3 ≤ d) : (BLinkGraph d).IsCycles := by
  intro v _hv
  cases v with
  | inl i =>
      rw [neighborSet_bLinkGraph_inl hd]
      apply Set.ncard_pair
      intro h
      have hi : next i = cycPrev i := Sum.inr.inj h
      apply next_next_ne_self hd i
      calc
        next (next i) = next (cycPrev i) := congrArg next hi
        _ = i := next_cycPrev hd i
  | inr i =>
      rw [neighborSet_bLinkGraph_inr hd]
      apply Set.ncard_pair
      intro h
      have hi : cycPrev i = next i := Sum.inl.inj h
      apply next_next_ne_self hd i
      calc
        next (next i) = next (cycPrev i) := congrArg next hi.symm
        _ = i := next_cycPrev hd i

lemma sum_eq_of_add_eq_add_sub {G : Type*} [AddCommGroup G] {y bi bj c : G}
    (h : y + bj = (y - bi) + c) : c = bi + bj := by
  have h0 : ((y - bi) + c) - (y + bj) = 0 := sub_eq_zero.mpr h.symm
  apply sub_eq_zero.mp
  abel_nf at h0 ⊢
  exact h0

lemma add_eq_add_sub_of_sum_eq {G : Type*} [AddCommGroup G] {y bi bj c : G}
    (h : c = bi + bj) : y + bj = (y - bi) + c := by
  rw [h]
  abel_nf

def bRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) : Vertex D (2 * D + 1) :=
  ⟨.B, y, hy⟩

def bLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (i : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) := by
  refine ⟨.A, y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i), ?_⟩
  change coordSum (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) = 0
  rw [coordSum_sub, hy, coordSum_cycleVec]
  ring

def bLinkDVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (j : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) := by
  refine ⟨.D, y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j), ?_⟩
  change coordSum (y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j)) =
    2 * permSum D (2 * D + 1)
  rw [coordSum_add, hy, coordSum_cycleVec]
  ring

lemma bRoot_adj_bLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (i : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (bRoot D y hy) (bLinkAVertex D y hy i) := by
  change ∃ b ∈ deletedModGraySet D,
    y = (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) + b
  refine ⟨_, mem_deletedModGraySet_index D i, ?_⟩
  abel_nf

lemma bRoot_adj_bLinkDVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (j : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (bRoot D y hy) (bLinkDVertex D y hy j) := by
  change ∃ b ∈ deletedModGraySet D,
    y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) = y + b
  exact ⟨_, mem_deletedModGraySet_index D j, rfl⟩

lemma bLinkAVertex_adj_bLinkDVertex_iff (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    (s0696Graph D).Adj (bLinkAVertex D y hy i) (bLinkDVertex D y hy j) ↔
      next i = j ∨ next j = i := by
  constructor
  · intro h
    change ∃ c ∈ deletedModCycleSumSet D,
      y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) =
        (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) + c at h
    obtain ⟨c, hc, heq⟩ := h
    obtain ⟨k, rfl⟩ := mem_deletedModCycleSumSet_iff.mp hc
    have hsum : modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) k) =
        modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) :=
      sum_eq_of_add_eq_add_sub heq
    have hu := modCycleSum_unique D hD k _ _
      (exists_permVecMod_cycleVec D i) (exists_permVecMod_cycleVec D j) hsum.symm
    rcases hu with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hik := modCycleVec_injective D hi
      have hjk := modCycleVec_injective D hj
      subst k
      exact Or.inl hjk.symm
    · have hik := modCycleVec_injective D hi
      have hjk := modCycleVec_injective D hj
      subst k
      exact Or.inr hik.symm
  · rintro (hij | hij)
    · subst j
      change ∃ c ∈ deletedModCycleSumSet D,
        y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next i)) =
          (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) + c
      refine ⟨_, mem_deletedModCycleSumSet_index D i, ?_⟩
      apply add_eq_add_sub_of_sum_eq
      simp [cycleSum, modVec_add]
    · subst i
      change ∃ c ∈ deletedModCycleSumSet D,
        y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) =
          (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next j))) + c
      refine ⟨_, mem_deletedModCycleSumSet_index D j, ?_⟩
      apply add_eq_add_sub_of_sum_eq
      simp [cycleSum, modVec_add, add_comm]

lemma not_adj_bLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (bLinkAVertex D y hy i) (bLinkAVertex D y hy j) := by
  intro h
  change False at h
  exact h

lemma not_adj_bLinkDVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (bLinkDVertex D y hy i) (bLinkDVertex D y hy j) := by
  intro h
  change False at h
  exact h

def bLinkMap (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) :
    Fin (deletedGrayVectors D).length ⊕ Fin (deletedGrayVectors D).length →
      (s0696Graph D).neighborSet (bRoot D y hy)
  | .inl i => ⟨bLinkAVertex D y hy i, bRoot_adj_bLinkAVertex D y hy i⟩
  | .inr j => ⟨bLinkDVertex D y hy j, bRoot_adj_bLinkDVertex D y hy j⟩

lemma bLinkMap_injective (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) :
    Function.Injective (bLinkMap D y hy) := by
  rintro (i | i) (j | j) h
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleVec_injective D (sub_right_inj.mp hc)
    subst j
    rfl
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.A = LayerTag.D at ht
    cases ht
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.D = LayerTag.A at ht
    cases ht
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleVec_injective D (add_left_cancel hc)
    subst j
    rfl

lemma bLinkMap_surjective (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) :
    Function.Surjective (bLinkMap D y hy) := by
  rintro ⟨⟨tag, z, hz⟩, hv⟩
  cases tag with
  | A =>
    change ∃ b ∈ deletedModGraySet D, y = z + b at hv
    obtain ⟨b, hb, hyz⟩ := hv
    obtain ⟨i, hi⟩ := mem_deletedModGraySet_iff.mp hb
    refine ⟨.inl i, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) = z
    rw [hi]
    exact sub_eq_iff_eq_add.mpr hyz
  | B =>
    change (s0696Graph D).Adj (bRoot D y hy) ⟨.B, z, hz⟩ at hv
    change False at hv
    exact hv.elim
  | D =>
    change ∃ b ∈ deletedModGraySet D,
      z = y + b at hv
    obtain ⟨b, hb, hzy⟩ := hv
    obtain ⟨j, hj⟩ := mem_deletedModGraySet_iff.mp hb
    refine ⟨.inr j, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) = z
    rw [hj]
    exact hzy.symm

def bLinkIso (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    BLinkGraph (deletedGrayVectors D).length ≃g
      (s0696Graph D).induce ((s0696Graph D).neighborSet (bRoot D y hy)) where
  toEquiv := Equiv.ofBijective (bLinkMap D y hy)
    ⟨bLinkMap_injective D y hy, bLinkMap_surjective D y hy⟩
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change (s0696Graph D).Adj (bLinkAVertex D y hy i) (bLinkAVertex D y hy j) ↔ False
      exact ⟨fun h ↦ (not_adj_bLinkAVertex D y hy i j h).elim, fun h ↦ h.elim⟩
    · exact bLinkAVertex_adj_bLinkDVertex_iff D y hy i j hD
    · change (s0696Graph D).Adj (bLinkDVertex D y hy i) (bLinkAVertex D y hy j) ↔
        (next j = i ∨ next i = j)
      rw [SimpleGraph.adj_comm]
      exact bLinkAVertex_adj_bLinkDVertex_iff D y hy j i hD
    · change (s0696Graph D).Adj (bLinkDVertex D y hy i) (bLinkDVertex D y hy j) ↔ False
      exact ⟨fun h ↦ (not_adj_bLinkDVertex D y hy i j h).elim, fun h ↦ h.elim⟩

lemma three_le_length_deletedGrayVectors (D : ℕ) (hD : 3 ≤ D) :
    3 ≤ (deletedGrayVectors D).length := by
  rw [length_deletedGrayVectors D hD]
  have hfac : 6 ≤ D.factorial := by
    simpa [Nat.factorial] using (Nat.factorial_le hD)
  omega

local instance bNeighborDecidableEq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) :
    DecidableEq ((s0696Graph D).neighborSet (bRoot D y hy)) :=
  Classical.decEq _

def actualBLinkWalk (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :=
  SimpleGraph.Walk.map (bLinkIso D y hy hD).toHom
    (bLinkWalk (deletedGrayVectors D).length (three_le_length_deletedGrayVectors D hD)
      (odd_length_deletedGrayVectors D hD))

lemma actualBLinkWalk_isHamiltonianCycle (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (actualBLinkWalk D y hy hD).IsHamiltonianCycle := by
  exact SimpleGraph.Walk.IsHamiltonianCycle.map
    (f := (bLinkIso D y hy hD).toHom) (bLinkIso D y hy hD).toEquiv.bijective
    (bLinkWalk_isHamiltonianCycle _ (three_le_length_deletedGrayVectors D hD)
      (odd_length_deletedGrayVectors D hD))

lemma actualBLinkWalk_length (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (actualBLinkWalk D y hy hD).length = 2 * (deletedGrayVectors D).length := by
  rw [actualBLinkWalk, SimpleGraph.Walk.length_map]
  exact length_bLinkWalk _ (three_le_length_deletedGrayVectors D hD)
    (odd_length_deletedGrayVectors D hD)

lemma induced_bNeighborGraph_connected (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (bRoot D y hy))).Connected :=
  (actualBLinkWalk_isHamiltonianCycle D y hy hD).connected

lemma induced_bNeighborGraph_isCycles (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (bRoot D y hy))).IsCycles :=
  isCycles_of_graphIso (bLinkIso D y hy hD)
    (isCycles_bLinkGraph (three_le_length_deletedGrayVectors D hD))

local instance vertexNeighborDecidableEq (D : ℕ) (v : Vertex D (2 * D + 1)) :
    DecidableEq ((s0696Graph D).neighborSet v) :=
  Classical.decEq _

lemma s0696_induced_neighborSet_hamiltonianCycle (D : ℕ) (hD : 3 ≤ D)
    (v : Vertex D (2 * D + 1)) :
    ∃ (a : (s0696Graph D).neighborSet v)
      (p : ((s0696Graph D).induce ((s0696Graph D).neighborSet v)).Walk a a),
      p.IsHamiltonianCycle ∧ p.length = 2 * (deletedGrayVectors D).length := by
  rcases v with ⟨tag, x, hx⟩
  cases tag with
  | A =>
    let hx0 : coordSum x = 0 := by simpa [layerSum] using hx
    have hv : (⟨.A, x, hx⟩ : Vertex D (2 * D + 1)) = aRoot D x hx0 := by
      rw [aRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    have h : ∃ (a : (s0696Graph D).neighborSet (aRoot D x hx0))
        (p : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (aRoot D x hx0))).Walk a a),
        p.IsHamiltonianCycle ∧ p.length = 2 * (deletedGrayVectors D).length :=
      ⟨_, actualALinkWalk D x hx0 hD, actualALinkWalk_isHamiltonianCycle D x hx0 hD,
        actualALinkWalk_length D x hx0 hD⟩
    rw [hv]
    exact h
  | B =>
    let hx0 : coordSum x = permSum D (2 * D + 1) := by simpa [layerSum] using hx
    have hv : (⟨.B, x, hx⟩ : Vertex D (2 * D + 1)) = bRoot D x hx0 := by
      rw [bRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    have h : ∃ (a : (s0696Graph D).neighborSet (bRoot D x hx0))
        (p : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (bRoot D x hx0))).Walk a a),
        p.IsHamiltonianCycle ∧ p.length = 2 * (deletedGrayVectors D).length :=
      ⟨_, actualBLinkWalk D x hx0 hD, actualBLinkWalk_isHamiltonianCycle D x hx0 hD,
        actualBLinkWalk_length D x hx0 hD⟩
    rw [hv]
    exact h
  | D =>
    let hx0 : coordSum x = 2 * permSum D (2 * D + 1) := by simpa [layerSum] using hx
    have hv : (⟨.D, x, hx⟩ : Vertex D (2 * D + 1)) = dRoot D x hx0 := by
      rw [dRoot, Vertex.mk.injEq]
      exact ⟨rfl, rfl⟩
    have h : ∃ (a : (s0696Graph D).neighborSet (dRoot D x hx0))
        (p : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (dRoot D x hx0))).Walk a a),
        p.IsHamiltonianCycle ∧ p.length = 2 * (deletedGrayVectors D).length :=
      ⟨_, actualDLinkWalk D x hx0 hD, actualDLinkWalk_isHamiltonianCycle D x hx0 hD,
        actualDLinkWalk_length D x hx0 hD⟩
    rw [hv]
    exact h

lemma s0696_induced_neighborSet_isCycles (D : ℕ) (hD : 3 ≤ D)
    (v : Vertex D (2 * D + 1)) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet v)).IsCycles := by
  rcases v with ⟨tag, x, hx⟩
  cases tag with
  | A =>
      let hx0 : coordSum x = 0 := by simpa [layerSum] using hx
      have hv : (⟨.A, x, hx⟩ : Vertex D (2 * D + 1)) = aRoot D x hx0 := by
        rw [aRoot, Vertex.mk.injEq]
        exact ⟨rfl, rfl⟩
      have h : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (aRoot D x hx0))).IsCycles :=
        induced_aNeighborGraph_isCycles D x hx0 hD
      rw [hv]
      exact h
  | B =>
      let hx0 : coordSum x = permSum D (2 * D + 1) := by simpa [layerSum] using hx
      have hv : (⟨.B, x, hx⟩ : Vertex D (2 * D + 1)) = bRoot D x hx0 := by
        rw [bRoot, Vertex.mk.injEq]
        exact ⟨rfl, rfl⟩
      have h : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (bRoot D x hx0))).IsCycles :=
        induced_bNeighborGraph_isCycles D x hx0 hD
      rw [hv]
      exact h
  | D =>
      let hx0 : coordSum x = 2 * permSum D (2 * D + 1) := by simpa [layerSum] using hx
      have hv : (⟨.D, x, hx⟩ : Vertex D (2 * D + 1)) = dRoot D x hx0 := by
        rw [dRoot, Vertex.mk.injEq]
        exact ⟨rfl, rfl⟩
      have h : ((s0696Graph D).induce
          ((s0696Graph D).neighborSet (dRoot D x hx0))).IsCycles :=
        induced_dNeighborGraph_isCycles D x hx0 hD
      rw [hv]
      exact h

end

end KiwiLean.S0696
