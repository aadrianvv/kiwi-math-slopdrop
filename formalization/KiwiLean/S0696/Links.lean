module

public import KiwiLean.S0696.Surface
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.List.Interleave
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

lemma exists_orderedTriangle_of_adj {a b d : Vertex D (2 * D + 1)}
    (ha : a.tag = .A) (hb : b.tag = .B) (hd : d.tag = .D)
    (hab : (s0696Graph D).Adj a b) (hbd : (s0696Graph D).Adj b d)
    (had : (s0696Graph D).Adj a d) (hD : 3 ≤ D) :
    ∃ t : OrderedTriangle D, a = t.a ∧ b = t.b ∧ d = t.d ∧
      (t.i = t.j ∨ t.i = next t.j) := by
  rcases a with ⟨ta, x, hx⟩
  rcases b with ⟨tb, y, hy⟩
  rcases d with ⟨td, z, hz⟩
  change ta = .A at ha
  change tb = .B at hb
  change td = .D at hd
  subst ta
  subst tb
  subst td
  have hab₀ := hab
  have had₀ := had
  change ∃ b₀ ∈ deletedModGraySet D, y = x + b₀ at hab
  change ∃ c ∈ deletedModCycleSumSet D, z = x + c at had
  obtain ⟨b₀, hb₀, hxy⟩ := hab
  obtain ⟨c, hc, hxz⟩ := had
  obtain ⟨i, hi⟩ := mem_deletedModGraySet_iff.mp hb₀
  obtain ⟨j, hj⟩ := mem_deletedModCycleSumSet_iff.mp hc
  let t : OrderedTriangle D :=
    ⟨x, by simpa [layerSum] using hx, i, j⟩
  have hat : (⟨.A, x, hx⟩ : Vertex D (2 * D + 1)) = t.a := rfl
  have hbt : (⟨.B, y, hy⟩ : Vertex D (2 * D + 1)) = t.b := by
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change y = x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)
    rw [hxy, hi]
  have hdt : (⟨.D, z, hz⟩ : Vertex D (2 * D + 1)) = t.d := by
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change z = x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)
    rw [hxz, hj]
  refine ⟨t, hat, hbt, hdt, ?_⟩
  apply (orderedTriangle_adjacencies_iff_index t hD).mp
  rw [← hat, ← hbt, ← hdt]
  exact ⟨hab₀, hbd, had₀⟩

def ALinkGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj
    | .inl i, .inr j => i = j ∨ i = next j
    | .inr j, .inl i => i = j ∨ i = next j
    | _, _ => False
  symm := ⟨by
    intro v w h
    cases v <;> cases w <;> simp_all⟩
  loopless := ⟨by
    intro v h
    cases v <;> simp at h⟩

def aLinkSeq (d : ℕ) (i : Fin (2 * d)) : Fin d ⊕ Fin d :=
  if i.val % 2 = 0 then
    .inl ⟨i.val / 2, by have := i.isLt; omega⟩
  else
    .inr ⟨i.val / 2, by have := i.isLt; omega⟩

def aLinkList (d : ℕ) : List (Fin d ⊕ Fin d) :=
  List.ofFn (aLinkSeq d)

lemma aLinkList_eq_interleave (d : ℕ) :
    aLinkList d = (List.ofFn fun i : Fin d ↦ Sum.inl i).interleave
      (List.ofFn fun i : Fin d ↦ Sum.inr i) := by
  rw [aLinkList, List.interleave_ofFn_ofFn_even]
  congr 1

lemma nodup_aLinkList (d : ℕ) : (aLinkList d).Nodup := by
  rw [aLinkList_eq_interleave]
  apply List.interleave_perm_append.nodup_iff.mpr
  rw [List.nodup_append]
  refine ⟨List.nodup_ofFn_ofInjective (fun _ _ h ↦ Sum.inl.inj h),
    List.nodup_ofFn_ofInjective (fun _ _ h ↦ Sum.inr.inj h), ?_⟩
  intro a ha b hb hab
  simp only [List.mem_ofFn] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  simp at hab

lemma isChain_aLinkList (d : ℕ) : (aLinkList d).IsChain (ALinkGraph d).Adj := by
  rw [aLinkList_eq_interleave]
  have h : List.Interleaves (ALinkGraph d).Adj
      (List.ofFn fun i : Fin d ↦ Sum.inr i)
      (List.ofFn fun i : Fin d ↦ Sum.inl i) := by
    rw [List.interleaves_ofFn_even]
    constructor
    · intro i
      exact Or.inl rfl
    · intro i hi
      exact Or.inr (next_eq_of_lt (i := ⟨i, by omega⟩) hi).symm
  exact (List.interleaves_iff_length_isChain_interleave.mp h).2

lemma head_aLinkList (d : ℕ) (hd : 0 < d) (hne : aLinkList d ≠ []) :
    (aLinkList d).head hne = Sum.inl ⟨0, hd⟩ := by
  simp [aLinkList, List.head_ofFn, aLinkSeq]

lemma getLast?_aLinkList (d : ℕ) (hd : 0 < d) :
    (aLinkList d).getLast? = some (Sum.inr ⟨d - 1, by omega⟩) := by
  cases d with
  | zero => omega
  | succ n =>
    rw [aLinkList, List.getLast?_eq_some_getLast (by simp),
      List.getLast_ofFn_succ (n := 2 * n + 1)]
    have hndiv : (2 * n + 1) / 2 = n := by omega
    simp [aLinkSeq, hndiv]

def aLinkClosedList (d : ℕ) (hd : 2 ≤ d) : List (Fin d ⊕ Fin d) :=
  aLinkList d ++ [Sum.inl ⟨0, by omega⟩]

lemma aLinkClosedList_ne_nil (d : ℕ) (hd : 2 ≤ d) : aLinkClosedList d hd ≠ [] := by
  simp [aLinkClosedList]

lemma isChain_aLinkClosedList (d : ℕ) (hd : 2 ≤ d) :
    (aLinkClosedList d hd).IsChain (ALinkGraph d).Adj := by
  apply List.IsChain.append (isChain_aLinkList d) (List.isChain_singleton _)
  intro x hx y hy
  rw [Option.mem_def] at hx hy
  rw [getLast?_aLinkList d (by omega)] at hx
  simp only [List.head?_cons] at hy
  have hx' := Option.some.inj hx
  have hy' := Option.some.inj hy
  subst x
  subst y
  exact Or.inr (by
    apply Fin.ext
    have hlast : ¬d - 1 + 1 < d := by omega
    simp [next, hlast])

lemma nodup_tail_append_head {α : Type*} (l : List α) (hl : l.Nodup) (hne : l ≠ []) :
    (l ++ [l.head hne]).tail.Nodup := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a l =>
    change (l ++ [a]).Nodup
    rw [List.nodup_cons] at hl
    rw [List.nodup_append]
    refine ⟨hl.2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    apply hl.1
    rw [← hy, ← hxy]
    exact hx

def aLinkWalk (d : ℕ) (hd : 2 ≤ d) :
    (ALinkGraph d).Walk (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) := by
  have hne : aLinkList d ≠ [] := by
    simp [aLinkList]
    omega
  apply SimpleGraph.Walk.copy
    (SimpleGraph.Walk.ofSupport (aLinkClosedList d hd) (aLinkClosedList_ne_nil d hd)
      (isChain_aLinkClosedList d hd))
  · simpa only [aLinkClosedList, List.head_append_of_ne_nil hne] using
      head_aLinkList d (by omega) hne
  · simp [aLinkClosedList]

lemma length_aLinkWalk (d : ℕ) (hd : 2 ≤ d) : (aLinkWalk d hd).length = 2 * d := by
  rw [aLinkWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  simp [aLinkClosedList, aLinkList]

lemma aLinkWalk_isCycle (d : ℕ) (hd : 2 ≤ d) : (aLinkWalk d hd).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  have hpnot : ¬(aLinkWalk d hd).Nil :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by rw [length_aLinkWalk]; omega)
  constructor
  · apply SimpleGraph.Walk.IsPath.mk'
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ hpnot]
    have hsupport : (aLinkWalk d hd).support = aLinkClosedList d hd := by
      rw [aLinkWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    rw [hsupport]
    have hne : aLinkList d ≠ [] := by
      simp [aLinkList]
      omega
    have hclosed : aLinkClosedList d hd = aLinkList d ++ [(aLinkList d).head hne] := by
      rw [aLinkClosedList, head_aLinkList d (by omega) hne]
    rw [hclosed]
    exact nodup_tail_append_head _ (nodup_aLinkList d) hne
  · rw [length_aLinkWalk]
    omega

lemma aLinkWalk_isHamiltonianCycle (d : ℕ) (hd : 2 ≤ d) :
    (aLinkWalk d hd).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨aLinkWalk_isCycle d hd, ?_⟩
  rw [length_aLinkWalk]
  simp [Nat.two_mul]

lemma aLinkGraph_connected (d : ℕ) (hd : 2 ≤ d) : (ALinkGraph d).Connected :=
  (aLinkWalk_isHamiltonianCycle d hd).connected

def cycPrev {d : ℕ} (i : Fin d) : Fin d :=
  if i.val = 0 then ⟨d - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

lemma next_cycPrev {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : next (cycPrev i) = i := by
  by_cases hi : i.val = 0
  · rw [cycPrev, ite_eq_left hi]
    have hnot : ¬d - 1 + 1 < d := by have := i.isLt; omega
    rw [next_eq_zero_of_not_lt hnot]
    apply Fin.ext
    exact hi.symm
  · rw [cycPrev, ite_eq_right hi]
    have hlt : i.val - 1 + 1 < d := by have := i.isLt; omega
    rw [next_eq_of_lt hlt]
    apply Fin.ext
    simp
    omega

lemma cycPrev_next {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : cycPrev (next i) = i := by
  by_cases hi : i.val + 1 < d
  · rw [next_eq_of_lt hi]
    have hne : ¬i.val + 1 = 0 := by omega
    rw [cycPrev, ite_eq_right hne]
    apply Fin.ext
    simp
  · rw [next_eq_zero_of_not_lt hi]
    rw [cycPrev, ite_eq_left rfl]
    apply Fin.ext
    change d - 1 = i.val
    have := i.isLt
    omega

lemma next_ne_self_early {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : next i ≠ i := by
  intro h
  exact next_next_ne_self hd i ((congrArg next h).trans h)

lemma neighborSet_aLinkGraph_inl {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (ALinkGraph d).neighborSet (.inl i) =
      ({Sum.inr i, Sum.inr (cycPrev i)} : Set (Fin d ⊕ Fin d)) := by
  ext v
  cases v with
  | inl j => simp [ALinkGraph, SimpleGraph.mem_neighborSet]
  | inr j =>
      change (i = j ∨ i = next j) ↔
        (Sum.inr j = Sum.inr i ∨ Sum.inr j = Sum.inr (cycPrev i))
      simp only [Sum.inr.injEq]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · have hj := congrArg cycPrev h
          rw [cycPrev_next hd j] at hj
          exact Or.inr hj.symm
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, next_cycPrev hd])

lemma neighborSet_aLinkGraph_inr {d : ℕ} (i : Fin d) :
    (ALinkGraph d).neighborSet (.inr i) =
      ({Sum.inl i, Sum.inl (next i)} : Set (Fin d ⊕ Fin d)) := by
  ext v
  cases v with
  | inl j =>
      change (j = i ∨ j = next i) ↔
        (Sum.inl j = Sum.inl i ∨ Sum.inl j = Sum.inl (next i))
      simp only [Sum.inl.injEq]
  | inr j => simp [ALinkGraph, SimpleGraph.mem_neighborSet]

lemma isCycles_aLinkGraph {d : ℕ} (hd : 3 ≤ d) : (ALinkGraph d).IsCycles := by
  intro v _hv
  cases v with
  | inl i =>
      rw [neighborSet_aLinkGraph_inl hd]
      apply Set.ncard_pair
      intro h
      have hi : i = cycPrev i := Sum.inr.inj h
      apply next_ne_self_early hd i
      calc
        next i = next (cycPrev i) := congrArg next hi
        _ = i := next_cycPrev hd i
  | inr i =>
      rw [neighborSet_aLinkGraph_inr]
      apply Set.ncard_pair
      intro h
      exact next_ne_self_early hd i (Sum.inl.inj h).symm

lemma isCycles_of_graphIso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (hG : G.IsCycles) : H.IsCycles := by
  intro v hv
  obtain ⟨u, rfl⟩ := e.toEquiv.surjective v
  have hu : (G.neighborSet u).Nonempty := by
    rcases hv with ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective w
    exact ⟨z, e.map_rel_iff.mp hw⟩
  have hset : H.neighborSet (e.toEquiv u) = e.toEquiv '' G.neighborSet u := by
    ext w
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective w
    constructor
    · intro hw
      exact ⟨z, e.map_rel_iff.mp hw, rfl⟩
    · rintro ⟨z', hz', heq⟩
      have hzz : z' = z := e.toEquiv.injective heq
      subst z'
      exact e.map_rel_iff.mpr hz'
  rw [hset, Set.ncard_image_of_injective _ e.toEquiv.injective]
  exact hG hu

lemma three_le_length_deletedGrayVectors_early (D : ℕ) (hD : 3 ≤ D) :
    3 ≤ (deletedGrayVectors D).length := by
  rw [length_deletedGrayVectors D hD]
  have hfac : 6 ≤ D.factorial := by
    simpa [Nat.factorial] using (Nat.factorial_le hD)
  omega

def aRoot (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0) :
    Vertex D (2 * D + 1) :=
  ⟨.A, x, hx⟩

def aLinkBVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (i : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) :=
  (⟨x, hx, i, i⟩ : OrderedTriangle D).b

def aLinkDVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (j : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) :=
  (⟨x, hx, j, j⟩ : OrderedTriangle D).d

lemma aRoot_adj_aLinkBVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (aRoot D x hx) (aLinkBVertex D x hx i) :=
  orderedTriangle_ab_adj (⟨x, hx, i, i⟩ : OrderedTriangle D)

lemma aRoot_adj_aLinkDVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (aRoot D x hx) (aLinkDVertex D x hx j) :=
  orderedTriangle_ad_adj (⟨x, hx, j, j⟩ : OrderedTriangle D)

lemma aLinkBVertex_adj_aLinkDVertex_iff (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i j : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    (s0696Graph D).Adj (aLinkBVertex D x hx i) (aLinkDVertex D x hx j) ↔
      i = j ∨ i = next j := by
  let t : OrderedTriangle D := ⟨x, hx, i, j⟩
  have h := orderedTriangle_adjacencies_iff_index t hD
  change (s0696Graph D).Adj t.b t.d ↔ (t.i = t.j ∨ t.i = next t.j)
  constructor
  · intro hbd
    exact h.mp ⟨orderedTriangle_ab_adj t, hbd, orderedTriangle_ad_adj t⟩
  · intro hi
    exact (h.mpr hi).2.1

lemma not_adj_aLinkBVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (aLinkBVertex D x hx i) (aLinkBVertex D x hx j) := by
  intro h
  change False at h
  exact h

lemma not_adj_aLinkDVertex (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (aLinkDVertex D x hx i) (aLinkDVertex D x hx j) := by
  intro h
  change False at h
  exact h

def aLinkMap (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0) :
    Fin (deletedGrayVectors D).length ⊕ Fin (deletedGrayVectors D).length →
      (s0696Graph D).neighborSet (aRoot D x hx)
  | .inl i => ⟨aLinkBVertex D x hx i, aRoot_adj_aLinkBVertex D x hx i⟩
  | .inr j => ⟨aLinkDVertex D x hx j, aRoot_adj_aLinkDVertex D x hx j⟩

lemma aLinkMap_injective (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) : Function.Injective (aLinkMap D x hx) := by
  rintro (i | i) (j | j) h
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleVec_injective D (add_left_cancel hc)
    subst j
    rfl
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.B = LayerTag.D at ht
    cases ht
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.D = LayerTag.B at ht
    cases ht
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i) =
      x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleSum_injective D hD (add_left_cancel hc)
    subst j
    rfl

lemma aLinkMap_surjective (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) : Function.Surjective (aLinkMap D x hx) := by
  rintro ⟨⟨tag, y, hy⟩, hv⟩
  cases tag with
  | A =>
    change (s0696Graph D).Adj (aRoot D x hx) ⟨.A, y, hy⟩ at hv
    change False at hv
    exact hv.elim
  | B =>
    change ∃ b ∈ deletedModGraySet D, y = x + b at hv
    obtain ⟨b, hb, hyx⟩ := hv
    obtain ⟨i, hi⟩ := mem_deletedModGraySet_iff.mp hb
    refine ⟨.inl i, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) = y
    rw [hyx, hi]
  | D =>
    change ∃ c ∈ deletedModCycleSumSet D, y = x + c at hv
    obtain ⟨c, hc, hyx⟩ := hv
    obtain ⟨j, hj⟩ := mem_deletedModCycleSumSet_iff.mp hc
    refine ⟨.inr j, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) = y
    rw [hyx, hj]

def aLinkIso (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (hD : 3 ≤ D) : ALinkGraph (deletedGrayVectors D).length ≃g
      (s0696Graph D).induce ((s0696Graph D).neighborSet (aRoot D x hx)) where
  toEquiv := Equiv.ofBijective (aLinkMap D x hx)
    ⟨aLinkMap_injective D x hx hD, aLinkMap_surjective D x hx⟩
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change (s0696Graph D).Adj (aLinkBVertex D x hx i) (aLinkBVertex D x hx j) ↔ False
      exact ⟨fun h ↦ (not_adj_aLinkBVertex D x hx i j h).elim, fun h ↦ h.elim⟩
    · exact aLinkBVertex_adj_aLinkDVertex_iff D x hx i j hD
    · change (s0696Graph D).Adj (aLinkDVertex D x hx i) (aLinkBVertex D x hx j) ↔
        (j = i ∨ j = next i)
      rw [SimpleGraph.adj_comm]
      exact aLinkBVertex_adj_aLinkDVertex_iff D x hx j i hD
    · change (s0696Graph D).Adj (aLinkDVertex D x hx i) (aLinkDVertex D x hx j) ↔ False
      exact ⟨fun h ↦ (not_adj_aLinkDVertex D x hx i j h).elim, fun h ↦ h.elim⟩

lemma two_le_length_deletedGrayVectors (D : ℕ) (hD : 3 ≤ D) :
    2 ≤ (deletedGrayVectors D).length := by
  rw [length_deletedGrayVectors D hD]
  have hfac : 6 ≤ D.factorial := by
    simpa [Nat.factorial] using (Nat.factorial_le hD)
  omega

local instance aNeighborDecidableEq (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) : DecidableEq ((s0696Graph D).neighborSet (aRoot D x hx)) :=
  Classical.decEq _

def actualALinkWalk (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (hD : 3 ≤ D) :=
  SimpleGraph.Walk.map (aLinkIso D x hx hD).toHom
    (aLinkWalk (deletedGrayVectors D).length (two_le_length_deletedGrayVectors D hD))

lemma actualALinkWalk_isHamiltonianCycle (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    (actualALinkWalk D x hx hD).IsHamiltonianCycle := by
  exact SimpleGraph.Walk.IsHamiltonianCycle.map
    (f := (aLinkIso D x hx hD).toHom) (aLinkIso D x hx hD).toEquiv.bijective
    (aLinkWalk_isHamiltonianCycle _ (two_le_length_deletedGrayVectors D hD))

lemma actualALinkWalk_length (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    (actualALinkWalk D x hx hD).length = 2 * (deletedGrayVectors D).length := by
  simp [actualALinkWalk, length_aLinkWalk]

lemma induced_aNeighborGraph_connected (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (aRoot D x hx))).Connected :=
  (actualALinkWalk_isHamiltonianCycle D x hx hD).connected

lemma induced_aNeighborGraph_isCycles (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (aRoot D x hx))).IsCycles :=
  isCycles_of_graphIso (aLinkIso D x hx hD)
    (isCycles_aLinkGraph (three_le_length_deletedGrayVectors_early D hD))

end

end KiwiLean.S0696
