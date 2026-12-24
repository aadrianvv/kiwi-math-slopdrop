module

public import KiwiLean.S0696.Stellar
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Logic.Equiv.Option

@[expose] public section

namespace KiwiLean.S0696

open scoped Classical

variable {α : Type*}

def segmentAdj (G : SimpleGraph α) (u v : α) : Option α → Option α → Prop
  | none, none => False
  | some a, some b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  | none, some a => a = u ∨ a = v
  | some a, none => a = u ∨ a = v

def segmentGraph (G : SimpleGraph α) (u v : α) : SimpleGraph (Option α) where
  Adj := segmentAdj G u v
  symm := ⟨by
    intro a b h
    cases a with
    | none =>
        cases b with
        | none => exact h
        | some b => exact h
    | some a =>
        cases b with
        | none => exact h
        | some b =>
            exact ⟨h.1.symm, by simpa only [and_comm, or_comm] using h.2⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | none => exact h
    | some a => exact G.loopless.irrefl a h.1⟩

lemma segmentAdj_none_some (G : SimpleGraph α) (u v a : α) :
    (segmentGraph G u v).Adj none (some a) ↔ a = u ∨ a = v := Iff.rfl

lemma segmentAdj_some_none (G : SimpleGraph α) (u v a : α) :
    (segmentGraph G u v).Adj (some a) none ↔ a = u ∨ a = v := Iff.rfl

lemma segmentAdj_some_some (G : SimpleGraph α) (u v a b : α) :
    (segmentGraph G u v).Adj (some a) (some b) ↔
      G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := Iff.rfl

def stellarLeft (G : SimpleGraph α) {u v x : α} (hx : G.Adj u x ∧ G.Adj v x) :
    G.neighborSet x := ⟨u, hx.1.symm⟩

def stellarRight (G : SimpleGraph α) {u v x : α} (hx : G.Adj u x ∧ G.Adj v x) :
    G.neighborSet x := ⟨v, hx.2.symm⟩

def commonLinkMap (G : SimpleGraph α) {u v x : α} (hx : G.Adj u x ∧ G.Adj v x) :
    Option (G.neighborSet x) → (stellarGraph G u v).neighborSet (some x)
  | none => ⟨none, Or.inr (Or.inr hx)⟩
  | some a => ⟨some a.val, by
      change (stellarGraph G u v).Adj (some x) (some a.val)
      rw [stellarAdj_some_some]
      exact ⟨a.property, by simp [hx.1.symm.ne, hx.2.symm.ne]⟩⟩

def commonLinkInv (G : SimpleGraph α) (u v x : α) :
    (stellarGraph G u v).neighborSet (some x) → Option (G.neighborSet x)
  | ⟨none, _⟩ => none
  | ⟨some a, h⟩ => some ⟨a, (stellarAdj_some_some G u v x a).mp h |>.1⟩

def commonLinkEquiv (G : SimpleGraph α) {u v x : α} (hx : G.Adj u x ∧ G.Adj v x) :
    Option (G.neighborSet x) ≃ (stellarGraph G u v).neighborSet (some x) where
  toFun := commonLinkMap G hx
  invFun := commonLinkInv G u v x
  left_inv a := by
    cases a with
    | none => rfl
    | some a => congr 1
  right_inv b := by
    rcases b with ⟨a, h⟩
    cases a with
    | none => apply Subtype.ext; rfl
    | some a => apply Subtype.ext; rfl

lemma commonLink_endpoint_iff (G : SimpleGraph α) {u v x y : α}
    (hx : G.Adj u x ∧ G.Adj v x) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) (a : G.neighborSet x) :
    (a.val = u ∨ a.val = v ∨ (G.Adj u a.val ∧ G.Adj v a.val)) ↔
      a = stellarLeft G hx ∨ a = stellarRight G hx := by
  simp only [stellarLeft, stellarRight, Subtype.ext_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · rcases hcommon a.val h.1 h.2 with heq | heq
      · have hp := a.property
        rw [heq] at hp
        exact (G.loopless.irrefl x hp).elim
      · have hp := a.property
        rw [heq] at hp
        exact (hxyadj hp).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

def commonLinkIso (G : SimpleGraph α) {u v x y : α}
    (hx : G.Adj u x ∧ G.Adj v x)
    (hxyadj : ¬G.Adj x y) (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    segmentGraph (neighborLink G x) (stellarLeft G hx) (stellarRight G hx) ≃g
      neighborLink (stellarGraph G u v) (some x) :=
  RelIso.mk (commonLinkEquiv G hx) (by
    intro a b
    cases a with
    | none =>
        cases b with
        | none => simp [segmentGraph, neighborLink]
        | some b =>
            change (stellarGraph G u v).Adj none (some b.val) ↔ _
            rw [stellarAdj_none_some, segmentAdj_none_some]
            exact commonLink_endpoint_iff G hx hxyadj hcommon b
    | some a =>
        cases b with
        | none =>
            change (stellarGraph G u v).Adj (some a.val) none ↔ _
            rw [stellarAdj_some_none, segmentAdj_some_none]
            exact commonLink_endpoint_iff G hx hxyadj hcommon a
        | some b =>
            change (stellarGraph G u v).Adj (some a.val) (some b.val) ↔ _
            rw [stellarAdj_some_some, segmentAdj_some_some]
            simp only [neighborLink, SimpleGraph.induce_adj, stellarLeft, stellarRight,
              Subtype.ext_iff])

def endpointLinkNone (G : SimpleGraph α) (u v : α) :
    (stellarGraph G u v).neighborSet (some u) :=
  ⟨none, Or.inl rfl⟩

def endpointLinkSome (G : SimpleGraph α) {u v : α} (huv : G.Adj u v)
    (a : G.neighborSet u) (ha : a.val ≠ v) :
    (stellarGraph G u v).neighborSet (some u) :=
  ⟨some a.val, by
    change (stellarGraph G u v).Adj (some u) (some a.val)
    rw [stellarAdj_some_some]
    refine ⟨a.property, ?_⟩
    simp [ha, huv.ne]⟩

def endpointLinkOptionMap (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    Option {a : G.neighborSet u // a ≠ ⟨v, huv⟩} →
      (stellarGraph G u v).neighborSet (some u)
  | none => endpointLinkNone G u v
  | some a => endpointLinkSome G huv a.val (by
      intro h
      apply a.property
      apply Subtype.ext
      exact h)

def endpointLinkOptionInv (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (stellarGraph G u v).neighborSet (some u) →
      Option {a : G.neighborSet u // a ≠ ⟨v, huv⟩}
  | ⟨none, _⟩ => none
  | ⟨some a, h⟩ => by
      have ha : G.Adj u a := (stellarAdj_some_some G u v u a).mp h |>.1
      have hav : a ≠ v := by
        intro hav
        subst a
        exact ((stellarAdj_some_some G u v u v).mp h).2 (Or.inl ⟨rfl, rfl⟩)
      exact some ⟨⟨a, ha⟩, by
        intro heq
        exact hav (congrArg Subtype.val heq)⟩

def endpointLinkOptionEquiv (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    Option {a : G.neighborSet u // a ≠ ⟨v, huv⟩} ≃
      (stellarGraph G u v).neighborSet (some u) where
  toFun := endpointLinkOptionMap G huv
  invFun := endpointLinkOptionInv G huv
  left_inv a := by
    cases a with
    | none => rfl
    | some a => congr 2
  right_inv b := by
    rcases b with ⟨a, h⟩
    cases a with
    | none => apply Subtype.ext; rfl
    | some a => apply Subtype.ext; rfl

noncomputable def endpointLinkEquiv (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    G.neighborSet u ≃ (stellarGraph G u v).neighborSet (some u) :=
  (Equiv.optionSubtypeNe (⟨v, huv⟩ : G.neighborSet u)).symm.trans
    (endpointLinkOptionEquiv G huv)

lemma endpointLinkEquiv_apply_of_eq (G : SimpleGraph α) {u v : α} (huv : G.Adj u v)
    (a : G.neighborSet u) (ha : a.val = v) :
    endpointLinkEquiv G huv a = endpointLinkNone G u v := by
  have ha' : a = ⟨v, huv⟩ := Subtype.ext ha
  subst a
  apply Subtype.ext
  simp [endpointLinkEquiv, endpointLinkOptionEquiv, endpointLinkOptionMap, endpointLinkNone]

lemma endpointLinkEquiv_apply_of_ne (G : SimpleGraph α) {u v : α} (huv : G.Adj u v)
    (a : G.neighborSet u) (ha : a.val ≠ v) :
    endpointLinkEquiv G huv a = endpointLinkSome G huv a ha := by
  have ha' : a ≠ ⟨v, huv⟩ := by
    intro h
    exact ha (congrArg Subtype.val h)
  apply Subtype.ext
  simp [endpointLinkEquiv, endpointLinkOptionEquiv, endpointLinkOptionMap, endpointLinkSome,
    Equiv.optionSubtypeNe_symm_of_ne ha']

noncomputable def endpointLinkIso (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    neighborLink G u ≃g neighborLink (stellarGraph G u v) (some u) :=
  RelIso.mk (endpointLinkEquiv G huv) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hav : a = v
    · rw [endpointLinkEquiv_apply_of_eq G huv ⟨a, ha⟩ hav]
      subst a
      by_cases hbv : b = v
      · rw [endpointLinkEquiv_apply_of_eq G huv ⟨b, hb⟩ hbv]
        subst b
        simp [endpointLinkNone, neighborLink]
      · rw [endpointLinkEquiv_apply_of_ne G huv ⟨b, hb⟩ hbv]
        change (stellarGraph G u v).Adj none (some b) ↔ G.Adj v b
        rw [stellarAdj_none_some]
        constructor
        · rintro (h | h | h)
          · exact (hb.ne' h).elim
          · exact (hbv h).elim
          · exact h.2
        · intro h
          exact Or.inr (Or.inr ⟨hb, h⟩)
    · rw [endpointLinkEquiv_apply_of_ne G huv ⟨a, ha⟩ hav]
      by_cases hbv : b = v
      · rw [endpointLinkEquiv_apply_of_eq G huv ⟨b, hb⟩ hbv]
        subst b
        change (stellarGraph G u v).Adj (some a) none ↔ G.Adj a v
        rw [stellarAdj_some_none]
        constructor
        · rintro (h | h | h)
          · exact (ha.ne h.symm).elim
          · exact (hav h).elim
          · exact h.2.symm
        · intro h
          exact Or.inr (Or.inr ⟨ha, h.symm⟩)
      · rw [endpointLinkEquiv_apply_of_ne G huv ⟨b, hb⟩ hbv]
        change (stellarGraph G u v).Adj (some a) (some b) ↔ G.Adj a b
        rw [stellarAdj_some_some]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          simp [hav, hbv])

def unaffectedLinkMap (G : SimpleGraph α) {u v a : α} (hau : a ≠ u) (hav : a ≠ v)
    (b : G.neighborSet a) : (stellarGraph G u v).neighborSet (some a) :=
  ⟨some b.val, by
    change (stellarGraph G u v).Adj (some a) (some b.val)
    rw [stellarAdj_some_some]
    exact ⟨b.property, by simp [hau, hav]⟩⟩

def unaffectedLinkInv (G : SimpleGraph α) {u v a : α} (hau : a ≠ u) (hav : a ≠ v)
    (ha : ¬(G.Adj u a ∧ G.Adj v a)) :
    (stellarGraph G u v).neighborSet (some a) → G.neighborSet a
  | ⟨none, h⟩ => by
      have h' : a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a) := h
      have hf : False := by
        rcases h' with h' | h' | h'
        · exact hau h'
        · exact hav h'
        · exact ha h'
      exact hf.elim
  | ⟨some b, h⟩ => ⟨b, (stellarAdj_some_some G u v a b).mp h |>.1⟩

def unaffectedLinkEquiv (G : SimpleGraph α) {u v a : α} (hau : a ≠ u) (hav : a ≠ v)
    (ha : ¬(G.Adj u a ∧ G.Adj v a)) :
    G.neighborSet a ≃ (stellarGraph G u v).neighborSet (some a) where
  toFun := unaffectedLinkMap G hau hav
  invFun := unaffectedLinkInv G hau hav ha
  left_inv b := by
    apply Subtype.ext
    rfl
  right_inv b := by
    rcases b with ⟨b, h⟩
    cases b with
    | none =>
        have h' : a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a) := h
        rcases h' with h' | h' | h'
        · exact (hau h').elim
        · exact (hav h').elim
        · exact (ha h').elim
    | some b => apply Subtype.ext; rfl

def unaffectedLinkIso (G : SimpleGraph α) {u v a : α} (hau : a ≠ u) (hav : a ≠ v)
    (ha : ¬(G.Adj u a ∧ G.Adj v a)) :
    neighborLink G a ≃g neighborLink (stellarGraph G u v) (some a) :=
  RelIso.mk (unaffectedLinkEquiv G hau hav ha) (by
    rintro ⟨b, hb⟩ ⟨c, hc⟩
    change (stellarGraph G u v).Adj (some b) (some c) ↔ G.Adj b c
    rw [stellarAdj_some_some]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro (⟨hbu, hcv⟩ | ⟨hbv, hcu⟩)
      · subst b
        subst c
        exact ha ⟨hb.symm, hc.symm⟩
      · subst b
        subst c
        exact ha ⟨hc.symm, hb.symm⟩)

lemma stellarGraph_swap (G : SimpleGraph α) (u v : α) :
    stellarGraph G u v = stellarGraph G v u := by
  ext a b
  cases a <;> cases b <;> simp [stellarGraph, stellarAdj] <;> tauto

noncomputable section

variable [Fintype α]

omit [Fintype α] in
lemma reachable_segment_some (G : SimpleGraph α) (u v : α) {a b : α}
    (hab : G.Reachable a b) :
    (segmentGraph G u v).Reachable (some a) (some b) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  refine Relation.ReflTransGen.trans_induction_on
    (motive := fun {a b} _ => (segmentGraph G u v).Reachable (some a) (some b)) hab ?_ ?_ ?_
  · intro a
    exact SimpleGraph.Reachable.refl _
  · intro a b h
    by_cases hrem : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases hrem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst b
        subst a
        exact (show (segmentGraph G u v).Adj (some u) none from Or.inl rfl).reachable.trans
          (show (segmentGraph G u v).Adj none (some v) from Or.inr rfl).reachable
      · subst b
        subst a
        exact (show (segmentGraph G u v).Adj (some v) none from Or.inr rfl).reachable.trans
          (show (segmentGraph G u v).Adj none (some u) from Or.inl rfl).reachable
    · exact (show (segmentGraph G u v).Adj (some a) (some b) from ⟨h, hrem⟩).reachable
  · intro a b c h₁ h₂ ih₁ ih₂
    exact ih₁.trans ih₂

omit [Fintype α] in
lemma preconnected_segment (G : SimpleGraph α) (u v : α) (hG : G.Preconnected) :
    (segmentGraph G u v).Preconnected := by
  intro a b
  cases a with
  | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.refl _
      | some b =>
          exact (show (segmentGraph G u v).Adj none (some u) from Or.inl rfl).reachable.trans
            (reachable_segment_some G u v (hG u b))
  | some a =>
      cases b with
      | none =>
          exact ((show (segmentGraph G u v).Adj none (some u) from Or.inl rfl).reachable.trans
            (reachable_segment_some G u v (hG u a))).symm
      | some b => exact reachable_segment_some G u v (hG a b)

omit [Fintype α] in
lemma neighborSet_segment_none (G : SimpleGraph α) (u v : α) :
    (segmentGraph G u v).neighborSet none = {some u, some v} := by
  ext a
  cases a <;> simp [segmentGraph, segmentAdj]

omit [Fintype α] in
lemma neighborSet_segment_some_of_ne (G : SimpleGraph α) {u v a : α}
    (hau : a ≠ u) (hav : a ≠ v) :
    (segmentGraph G u v).neighborSet (some a) = some '' G.neighborSet a := by
  ext b
  cases b with
  | none => simp [segmentGraph, segmentAdj, hau, hav]
  | some b => simp [segmentGraph, segmentAdj, SimpleGraph.mem_neighborSet, hau, hav]

omit [Fintype α] in
lemma neighborSet_segment_some_left (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (segmentGraph G u v).neighborSet (some u) =
      insert none (some '' (G.neighborSet u \ {v})) := by
  ext b
  cases b with
  | none => simp [segmentGraph, segmentAdj]
  | some b =>
      simp [segmentGraph, segmentAdj, SimpleGraph.mem_neighborSet,
        huv.ne, and_comm, or_comm]

omit [Fintype α] in
lemma neighborSet_segment_some_right (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (segmentGraph G u v).neighborSet (some v) =
      insert none (some '' (G.neighborSet v \ {u})) := by
  ext b
  cases b with
  | none => simp [segmentGraph, segmentAdj]
  | some b =>
      simp [segmentGraph, segmentAdj, SimpleGraph.mem_neighborSet,
        huv.ne', and_comm]

lemma isCycles_segment (G : SimpleGraph α) (hG : G.IsCycles) {u v : α}
    (huv : G.Adj u v) : (segmentGraph G u v).IsCycles := by
  intro a ha
  cases a with
  | none =>
      rw [neighborSet_segment_none]
      exact Set.ncard_pair (by simpa using huv.ne)
  | some a =>
      have haOld : (G.neighborSet a).Nonempty := by
        rcases ha with ⟨b, hb⟩
        cases b with
        | none =>
            have ha' : a = u ∨ a = v := hb
            rcases ha' with rfl | rfl
            · exact ⟨v, huv⟩
            · exact ⟨u, huv.symm⟩
        | some b => exact ⟨b, hb.1⟩
      by_cases hau : a = u
      · subst a
        rw [neighborSet_segment_some_left G huv,
          Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective α),
          Set.ncard_sdiff_singleton_of_mem (s := G.neighborSet u) (a := v) huv]
        have hcard := hG haOld
        omega
      by_cases hav : a = v
      · subst a
        rw [neighborSet_segment_some_right G huv,
          Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective α),
          Set.ncard_sdiff_singleton_of_mem (s := G.neighborSet v) (a := u) huv.symm]
        have hcard := hG haOld
        omega
      rw [neighborSet_segment_some_of_ne G hau hav,
        Set.ncard_image_of_injective _ (Option.some_injective α)]
      exact hG haOld

omit [Fintype α] in
lemma isCycles_of_iso {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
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

noncomputable def HamiltonianCycle {α : Type*} {G : SimpleGraph α} {a : α}
    (p : G.Walk a a) : Prop :=
  @SimpleGraph.Walk.IsHamiltonianCycle α (Classical.decEq α) G a p

omit [Fintype α] in
lemma hamiltonianCycle_of_isHamiltonianCycle {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {a : α} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) : HamiltonianCycle p := by
  unfold HamiltonianCycle
  convert hp using 1

omit [Fintype α] in
lemma isHamiltonianCycle_of_hamiltonianCycle {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {a : α} {p : G.Walk a a}
    (hp : HamiltonianCycle p) : p.IsHamiltonianCycle := by
  unfold HamiltonianCycle at hp
  convert hp using 1

def AllLinkCycles (G : SimpleGraph α) : Prop :=
  ∀ v, ∃ (a : G.neighborSet v) (p : (neighborLink G v).Walk a a),
    HamiltonianCycle p ∧ (neighborLink G v).IsCycles

omit [Fintype α] in
lemma linkCycleData_of_iso {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (h : ∃ (a : α) (p : G.Walk a a), HamiltonianCycle p ∧ G.IsCycles) :
    ∃ (b : β) (q : H.Walk b b), HamiltonianCycle q ∧ H.IsCycles := by
  rcases h with ⟨a, p, hp, hcyc⟩
  refine ⟨e a, p.map e.toHom, ?_, isCycles_of_iso e hcyc⟩
  unfold HamiltonianCycle at hp ⊢
  convert hp.map (f := e.toHom) e.toEquiv.bijective using 1

lemma exists_hamiltonianCycle_stellar_none (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    ∃ (a : (stellarGraph G u v).neighborSet none)
      (p : (neighborLink (stellarGraph G u v) none).Walk a a),
      p.IsHamiltonianCycle ∧ (neighborLink (stellarGraph G u v) none).IsCycles := by
  let H := stellarGraph G u v
  let L := neighborLink H none
  let U : H.neighborSet none := ⟨some u, Or.inl rfl⟩
  let X : H.neighborSet none := ⟨some x, Or.inr (Or.inr ⟨hx.1, hx.2⟩)⟩
  let V : H.neighborSet none := ⟨some v, Or.inr (Or.inl rfl)⟩
  let Y : H.neighborSet none := ⟨some y, Or.inr (Or.inr ⟨hy.1, hy.2⟩)⟩
  have hUXne : U ≠ X := by
    intro h
    exact hx.1.ne (Option.some.inj (congrArg Subtype.val h))
  have hUVne : U ≠ V := by
    intro h
    exact huv.ne (Option.some.inj (congrArg Subtype.val h))
  have hUYne : U ≠ Y := by
    intro h
    exact hy.1.ne (Option.some.inj (congrArg Subtype.val h))
  have hXVne : X ≠ V := by
    intro h
    exact hx.2.ne' (Option.some.inj (congrArg Subtype.val h))
  have hXYne : X ≠ Y := by
    intro h
    exact hxy (Option.some.inj (congrArg Subtype.val h))
  have hVYne : V ≠ Y := by
    intro h
    exact hy.2.ne (Option.some.inj (congrArg Subtype.val h))
  have hUX : L.Adj U X := by
    change H.Adj (some u) (some x)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hx.1, ?_⟩
    simp [hx.2.ne', huv.ne, hx.1.ne']
  have hXV : L.Adj X V := by
    change H.Adj (some x) (some v)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hx.2.symm, ?_⟩
    simp [hx.1.ne', hx.2.ne', huv.ne']
  have hVY : L.Adj V Y := by
    change H.Adj (some v) (some y)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hy.2, ?_⟩
    simp [huv.ne', hy.2.ne', hy.1.ne']
  have hYU : L.Adj Y U := by
    change H.Adj (some y) (some u)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hy.1.symm, ?_⟩
    simp [hy.1.ne', hy.2.ne', huv.ne]
  let q : L.Walk X U := .cons hXV (.cons hVY (.cons hYU .nil))
  let p : L.Walk U U := .cons hUX q
  have hqpath : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp [q, hXVne, hXYne, hUXne.symm, hVYne, hUVne.symm, hUYne.symm]
  have hsnd : p.snd = X := by simp [p]
  have hpcycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · rw [show p.tail = q.copy hsnd.symm rfl by
        simp [p, SimpleGraph.Walk.tail_cons]]
      exact (SimpleGraph.Walk.isPath_copy q hsnd.symm rfl).mpr hqpath
    · simp [p, q]
  have hcard : Fintype.card (H.neighborSet none) = 4 := by
    change Fintype.card {x // H.Adj none x} = 4
    rw [Fintype.card_of_subtype (H.neighborFinset none) (H.mem_neighborFinset none)]
    exact degree_stellar_none G huv hx hy hxy hcommon
  have hUV : ¬L.Adj U V := by
    change ¬H.Adj (some u) (some v)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    simp
  have hVU : ¬L.Adj V U := fun h => hUV h.symm
  have hXY : ¬L.Adj X Y := by
    change ¬H.Adj (some x) (some y)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    exact fun h => hxyadj h.1
  have hYX : ¬L.Adj Y X := fun h => hXY h.symm
  have ha' (a : H.neighborSet none) : a = U ∨ a = X ∨ a = V ∨ a = Y := by
    have ha : a.val ∈ H.neighborFinset none := by
      rw [H.mem_neighborFinset]
      exact a.property
    change a.val ∈ (stellarGraph G u v).neighborFinset none at ha
    rw [neighborFinset_stellar_none G hx hy hcommon] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hU : L.neighborSet U = {X, Y} := by
    ext a
    have ha := ha' a
    change L.Adj U a ↔ a = X ∨ a = Y
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hUXne, hUYne]
    · simp [hUX, hXYne]
    · simp [hUV, hXVne.symm, hVYne]
    · simp [hYU.symm, hXYne.symm]
  have hX : L.neighborSet X = {U, V} := by
    ext a
    have ha := ha' a
    change L.Adj X a ↔ a = U ∨ a = V
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hUX.symm, hUVne]
    · simp [hUXne.symm, hXVne]
    · simp [hXV, hUVne.symm]
    · simp [hXY, hUYne.symm, hVYne.symm]
  have hV : L.neighborSet V = {X, Y} := by
    ext a
    have ha := ha' a
    change L.Adj V a ↔ a = X ∨ a = Y
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hVU, hUXne, hUYne]
    · simp [hXV.symm, hXYne]
    · simp [hXVne.symm, hVYne]
    · simp [hVY, hXYne.symm]
  have hY : L.neighborSet Y = {U, V} := by
    ext a
    have ha := ha' a
    change L.Adj Y a ↔ a = U ∨ a = V
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hYU, hUVne]
    · simp [hYX, hUXne.symm, hXVne]
    · simp [hVY.symm, hUVne.symm]
    · simp [hUYne.symm, hVYne.symm]
  refine ⟨U, p, ?_, ?_⟩
  · refine SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hpcycle, ?_⟩
    have hplen : p.length = 4 := by simp [p, q]
    exact hplen.trans hcard.symm
  · intro a _
    rcases ha' a with rfl | rfl | rfl | rfl
    · rw [hU]
      exact Set.ncard_pair hXYne
    · rw [hX]
      exact Set.ncard_pair hUVne
    · rw [hV]
      exact Set.ncard_pair hXYne
    · rw [hY]
      exact Set.ncard_pair hUVne

lemma commonLink_preconnected_isCycles (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y)
    (hpre : (neighborLink G x).Preconnected) (hcyc : (neighborLink G x).IsCycles) :
    (neighborLink (stellarGraph G u v) (some x)).Preconnected ∧
      (neighborLink (stellarGraph G u v) (some x)).IsCycles := by
  let e := commonLinkIso G hx hxyadj hcommon
  have hsegpre := preconnected_segment (neighborLink G x)
    (stellarLeft G hx) (stellarRight G hx) hpre
  have huv' : (neighborLink G x).Adj (stellarLeft G hx) (stellarRight G hx) := huv
  have hsegcyc := isCycles_segment (neighborLink G x) hcyc huv'
  exact ⟨e.preconnected_iff.mp hsegpre, isCycles_of_iso e hsegcyc⟩

omit [Fintype α] in
lemma exists_hamiltonianCycle_of_preconnected_isCycles {G : SimpleGraph α} [Finite α]
    (hG : G.Preconnected) (hcyc : G.IsCycles) {v : α} (hv : (G.neighborSet v).Nonempty) :
    ∃ p : G.Walk v v, p.IsHamiltonianCycle := by
  let c := G.connectedComponentMk v
  have hsupp : c.supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact @Subsingleton.elim G.ConnectedComponent hG.subsingleton_connectedComponent _ _
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv
  refine ⟨p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, ?_⟩⟩
  intro w
  rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts, hsupp]
  exact Set.mem_univ w

lemma exists_hamiltonianCycle_commonLink (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y)
    (hpre : (neighborLink G x).Preconnected) (hcyc : (neighborLink G x).IsCycles) :
    ∃ (a : (stellarGraph G u v).neighborSet (some x))
      (p : (neighborLink (stellarGraph G u v) (some x)).Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨hpre', hcyc'⟩ := commonLink_preconnected_isCycles G huv hx hxyadj hcommon hpre hcyc
  let N : (stellarGraph G u v).neighborSet (some x) := commonLinkMap G hx none
  let U : (stellarGraph G u v).neighborSet (some x) :=
    commonLinkMap G hx (some (stellarLeft G hx))
  have hNU : (neighborLink (stellarGraph G u v) (some x)).Adj N U := by
    change (stellarGraph G u v).Adj none (some u)
    exact Or.inl rfl
  refine ⟨N, ?_⟩
  convert exists_hamiltonianCycle_of_preconnected_isCycles (v := N) hpre' hcyc' ⟨U, hNU⟩ using 1
  funext p
  congr 1

lemma allLinkCycles_stellar (G : SimpleGraph α) {u v x y : α}
    (h : StellarEdgeData G u v x y) (hG : AllLinkCycles G) :
    AllLinkCycles (stellarGraph G u v) := by
  rcases h with ⟨huv, hx, hy, hxy, hxyadj, hcommon⟩
  intro w
  cases w with
  | none =>
      rcases exists_hamiltonianCycle_stellar_none G huv hx hy hxy hxyadj hcommon with
        ⟨a, p, hp, hcyc⟩
      exact ⟨a, p, hamiltonianCycle_of_isHamiltonianCycle hp, hcyc⟩
  | some a =>
      by_cases hau : a = u
      · subst a
        exact linkCycleData_of_iso (endpointLinkIso G huv) (hG u)
      by_cases hav : a = v
      · subst a
        rw [stellarGraph_swap]
        exact linkCycleData_of_iso (endpointLinkIso G huv.symm) (hG v)
      by_cases ha : G.Adj u a ∧ G.Adj v a
      · rcases hcommon a ha.1 ha.2 with hax | hay
        · subst a
          rcases hG x with ⟨b, p, hp, hcyc⟩
          have hp' := isHamiltonianCycle_of_hamiltonianCycle hp
          have hpre := hp'.connected.preconnected
          have hcyc' := (commonLink_preconnected_isCycles G huv hx hxyadj hcommon hpre hcyc).2
          obtain ⟨c, q, hq⟩ :=
            exists_hamiltonianCycle_commonLink G huv hx hxyadj hcommon hpre hcyc
          exact ⟨c, q, hamiltonianCycle_of_isHamiltonianCycle hq, hcyc'⟩
        · subst a
          have hyxadj : ¬G.Adj y x := fun h => hxyadj h.symm
          have hcommon' : ∀ w, G.Adj u w → G.Adj v w → w = y ∨ w = x :=
            fun w hu hv => (hcommon w hu hv).symm
          rcases hG y with ⟨b, p, hp, hcyc⟩
          have hp' := isHamiltonianCycle_of_hamiltonianCycle hp
          have hpre := hp'.connected.preconnected
          have hcyc' := (commonLink_preconnected_isCycles G huv hy hyxadj hcommon' hpre hcyc).2
          obtain ⟨c, q, hq⟩ :=
            exists_hamiltonianCycle_commonLink G huv hy hyxadj hcommon' hpre hcyc
          exact ⟨c, q, hamiltonianCycle_of_isHamiltonianCycle hq, hcyc'⟩
      · exact linkCycleData_of_iso (unaffectedLinkIso G hau hav ha) (hG a)

lemma allLinkCycles_nestGraph (G : SimpleGraph α) {u v x y : α}
    (h : StellarEdgeData G v u x y) (hG : AllLinkCycles G) (k : ℕ) :
    AllLinkCycles (nestGraph G u v k) := by
  induction k with
  | zero => exact hG
  | succ k ih =>
      change AllLinkCycles
        (stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k))
      exact @allLinkCycles_stellar (Nest α k) (nestFintype k) (nestGraph G u v k)
        (nestCurrent v k) (nestLift u k) (nestLift x k) (nestLift y k)
        (stellarEdgeData_nest G h k) ih

end

end KiwiLean.S0696
