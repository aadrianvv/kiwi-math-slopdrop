module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0696

universe u

open scoped Classical

variable {α : Type*}

def stellarAdj (G : SimpleGraph α) (u v : α) : Option α → Option α → Prop
  | none, none => False
  | some a, some b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  | none, some a => a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a)
  | some a, none => a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a)

def stellarGraph (G : SimpleGraph α) (u v : α) : SimpleGraph (Option α) where
  Adj := stellarAdj G u v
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

lemma stellarAdj_none_none (G : SimpleGraph α) (u v : α) :
    ¬(stellarGraph G u v).Adj none none := by
  simp [stellarGraph]

lemma stellarAdj_none_some (G : SimpleGraph α) (u v a : α) :
    (stellarGraph G u v).Adj none (some a) ↔
      a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a) := Iff.rfl

lemma stellarAdj_some_none (G : SimpleGraph α) (u v a : α) :
    (stellarGraph G u v).Adj (some a) none ↔
      a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a) := Iff.rfl

lemma stellarAdj_some_some (G : SimpleGraph α) (u v a b : α) :
    (stellarGraph G u v).Adj (some a) (some b) ↔
      G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := Iff.rfl

abbrev neighborLink (G : SimpleGraph α) (v : α) : SimpleGraph (G.neighborSet v) :=
  G.induce (G.neighborSet v)

def CommonPair (G : SimpleGraph α) (a b x y : α) : Prop :=
  (G.Adj a x ∧ G.Adj b x) ∧ (G.Adj a y ∧ G.Adj b y) ∧
    x ≠ y ∧ ¬G.Adj x y ∧ ∀ w, G.Adj a w → G.Adj b w → w = x ∨ w = y

def StellarEdgeData (G : SimpleGraph α) (a b x y : α) : Prop :=
  G.Adj a b ∧ CommonPair G a b x y

lemma commonPair_swap (G : SimpleGraph α) {a b x y : α}
    (h : CommonPair G a b x y) : CommonPair G b a x y := by
  rcases h with ⟨⟨hax, hbx⟩, ⟨hay, hby⟩, hxy, hxyadj, hcommon⟩
  exact ⟨⟨hbx, hax⟩, ⟨hby, hay⟩, hxy, hxyadj,
    fun w hbw haw => hcommon w haw hbw⟩

lemma stellarEdgeData_swap (G : SimpleGraph α) {a b x y : α}
    (h : StellarEdgeData G a b x y) : StellarEdgeData G b a x y :=
  ⟨h.1.symm, commonPair_swap G h.2⟩

lemma stellarEdgeData_none_right (G : SimpleGraph α) {c a x y : α}
    (h : StellarEdgeData G c a x y) :
    StellarEdgeData (stellarGraph G c a) none (some a) (some x) (some y) := by
  rcases h with ⟨hca, ⟨hcx, hax⟩, ⟨hcy, hay⟩, hxy, hxyadj, hcommon⟩
  have hca_ne : c ≠ a := hca.ne
  have hxc : x ≠ c := hcx.ne'
  have hyc : y ≠ c := hcy.ne'
  constructor
  · exact Or.inr (Or.inl rfl)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨hcx, hax⟩)
  · refine ⟨hax, ?_⟩
    intro hremove
    rcases hremove with h | h
    · exact hca_ne h.1.symm
    · exact hxc h.2
  · exact Or.inr (Or.inr ⟨hcy, hay⟩)
  · refine ⟨hay, ?_⟩
    intro hremove
    rcases hremove with h | h
    · exact hca_ne h.1.symm
    · exact hyc h.2
  · simpa using hxy
  · intro hadj
    exact hxyadj hadj.1
  · intro w hwnone hwa
    cases w with
    | none => exact (stellarAdj_none_none G c a hwnone).elim
    | some z =>
        have hz : z = c ∨ z = a ∨ (G.Adj c z ∧ G.Adj a z) := hwnone
        rcases hz with rfl | rfl | hz
        · exact (hwa.2 (Or.inr ⟨rfl, rfl⟩)).elim
        · exact (G.loopless.irrefl z hwa.1).elim
        · rcases hcommon z hz.1 hz.2 with h | h
          · exact Or.inl (congrArg some h)
          · exact Or.inr (congrArg some h)

lemma reachable_stellar_some (G : SimpleGraph α) (u v : α) {a b : α}
    (hab : G.Reachable a b) :
    (stellarGraph G u v).Reachable (some a) (some b) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  refine Relation.ReflTransGen.trans_induction_on
    (motive := fun {a b} _ => (stellarGraph G u v).Reachable (some a) (some b)) hab ?_ ?_ ?_
  · intro a
    exact SimpleGraph.Reachable.refl _
  · intro a b h
    by_cases hrem : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases hrem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst b
        subst a
        exact (show (stellarGraph G u v).Adj (some u) none from Or.inl rfl).reachable.trans
          (show (stellarGraph G u v).Adj none (some v) from Or.inr (Or.inl rfl)).reachable
      · subst b
        subst a
        exact (show (stellarGraph G u v).Adj (some v) none from Or.inr (Or.inl rfl)).reachable.trans
          (show (stellarGraph G u v).Adj none (some u) from Or.inl rfl).reachable
    · exact (show (stellarGraph G u v).Adj (some a) (some b) from ⟨h, hrem⟩).reachable
  · intro a b c h₁ h₂ ih₁ ih₂
    exact ih₁.trans ih₂

lemma preconnected_stellar (G : SimpleGraph α) (u v : α) (hG : G.Preconnected) :
    (stellarGraph G u v).Preconnected := by
  intro a b
  cases a with
  | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.refl _
      | some b =>
          exact (show (stellarGraph G u v).Adj none (some u) from Or.inl rfl).reachable.trans
            (reachable_stellar_some G u v (hG u b))
  | some a =>
      cases b with
      | none =>
          exact ((show (stellarGraph G u v).Adj none (some u) from Or.inl rfl).reachable.trans
            (reachable_stellar_some G u v (hG u a))).symm
      | some b => exact reachable_stellar_some G u v (hG a b)

lemma connected_stellar (G : SimpleGraph α) (u v : α) (hG : G.Connected) :
    (stellarGraph G u v).Connected :=
  SimpleGraph.Connected.mk (nonempty := hG.nonempty.map (fun a => some a))
    (preconnected_stellar G u v hG.preconnected)

def Nest (α : Type u) : ℕ → Type u
  | 0 => α
  | k + 1 => Option (Nest α k)

def nestLift (a : α) : (k : ℕ) → Nest α k
  | 0 => a
  | k + 1 => some (nestLift a k)

def nestCurrent (v : α) : (k : ℕ) → Nest α k
  | 0 => v
  | _k + 1 => none

def nestGraph (G : SimpleGraph α) (u v : α) : (k : ℕ) → SimpleGraph (Nest α k)
  | 0 => G
  | k + 1 => stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k)

lemma stellarEdgeData_nest (G : SimpleGraph α) {u v x y : α}
    (h : StellarEdgeData G v u x y) (k : ℕ) :
    StellarEdgeData (nestGraph G u v k) (nestCurrent v k) (nestLift u k)
      (nestLift x k) (nestLift y k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      change StellarEdgeData
        (stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k))
        none (some (nestLift u k)) (some (nestLift x k)) (some (nestLift y k))
      exact stellarEdgeData_none_right _ ih

lemma connected_nestGraph (G : SimpleGraph α) (u v : α) (hG : G.Connected) (k : ℕ) :
    (nestGraph G u v k).Connected := by
  induction k with
  | zero => exact hG
  | succ k ih =>
      change (stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k)).Connected
      exact connected_stellar _ _ _ ih

noncomputable section

variable [Fintype α]

@[instance_reducible] def nestFintype : (k : ℕ) → Fintype (Nest α k)
  | 0 => show Fintype α from inferInstance
  | k + 1 =>
      letI := nestFintype k
      show Fintype (Option (Nest α k)) from inferInstance

local instance nestFintypeInst (k : ℕ) : Fintype (Nest α k) := nestFintype k

lemma card_nest (k : ℕ) : Fintype.card (Nest α k) = Fintype.card α + k := by
  induction k with
  | zero => simp [Nest]
  | succ k ih =>
      change Fintype.card (Option (Nest α k)) = Fintype.card α + (k + 1)
      rw [Fintype.card_option, ih]
      omega

lemma mem_stellar_neighborFinset_none (G : SimpleGraph α) (u v : α) (a : Option α) :
    a ∈ (stellarGraph G u v).neighborFinset none ↔
      a = some u ∨ a = some v ∨ ∃ x : α, a = some x ∧ G.Adj u x ∧ G.Adj v x := by
  rw [SimpleGraph.mem_neighborFinset]
  cases a with
  | none => simp [stellarGraph]
  | some a => simp [stellarGraph, stellarAdj]

lemma mem_stellar_neighborFinset_some (G : SimpleGraph α) (u v a : α) (b : Option α) :
    b ∈ (stellarGraph G u v).neighborFinset (some a) ↔
      (b = none ∧ (a = u ∨ a = v ∨ (G.Adj u a ∧ G.Adj v a))) ∨
      ∃ c : α, b = some c ∧ G.Adj a c ∧
        ¬((a = u ∧ c = v) ∨ (a = v ∧ c = u)) := by
  rw [SimpleGraph.mem_neighborFinset]
  cases b with
  | none => simp [stellarGraph, stellarAdj]
  | some b => simp [stellarGraph, stellarAdj]

lemma neighborFinset_stellar_some_left (G : SimpleGraph α) {u v : α}
    (huv : G.Adj u v) :
    (stellarGraph G u v).neighborFinset (some u) =
      insert none ((G.neighborFinset u).erase v |>.image some) := by
  apply Finset.ext
  intro b
  rw [mem_stellar_neighborFinset_some]
  cases b with
  | none => simp [huv.ne, SimpleGraph.irrefl]
  | some b =>
      simp [SimpleGraph.mem_neighborFinset, huv.ne, and_comm]

lemma neighborFinset_stellar_some_right (G : SimpleGraph α) {u v : α}
    (huv : G.Adj u v) :
    (stellarGraph G u v).neighborFinset (some v) =
      insert none ((G.neighborFinset v).erase u |>.image some) := by
  apply Finset.ext
  intro b
  rw [mem_stellar_neighborFinset_some]
  cases b with
  | none => simp [huv.ne', SimpleGraph.irrefl]
  | some b =>
      simp [SimpleGraph.mem_neighborFinset, huv.ne', and_comm, or_comm]

lemma neighborFinset_stellar_some_of_common (G : SimpleGraph α) {u v x : α}
    (hx : G.Adj u x ∧ G.Adj v x) :
    (stellarGraph G u v).neighborFinset (some x) =
      insert none ((G.neighborFinset x).image some) := by
  have hxu : x ≠ u := hx.1.symm.ne
  have hxv : x ≠ v := hx.2.symm.ne
  apply Finset.ext
  intro b
  rw [mem_stellar_neighborFinset_some]
  cases b with
  | none => simp [hx]
  | some b =>
      simp [SimpleGraph.mem_neighborFinset, hxu, hxv]

lemma neighborFinset_stellar_some_of_other (G : SimpleGraph α) {u v a : α}
    (hau : a ≠ u) (hav : a ≠ v) (ha : ¬(G.Adj u a ∧ G.Adj v a)) :
    (stellarGraph G u v).neighborFinset (some a) = (G.neighborFinset a).image some := by
  apply Finset.ext
  intro b
  rw [mem_stellar_neighborFinset_some]
  cases b with
  | none => simp [hau, hav, ha]
  | some b =>
      simp [SimpleGraph.mem_neighborFinset, hau, hav]

lemma degree_stellar_some_left (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (stellarGraph G u v).degree (some u) = G.degree u := by
  have hmem : v ∈ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact huv
  have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
  change ((stellarGraph G u v).neighborFinset (some u)).card = (G.neighborFinset u).card
  rw [neighborFinset_stellar_some_left G huv, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective α), Finset.card_erase_of_mem hmem]
  omega

lemma degree_stellar_some_right (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (stellarGraph G u v).degree (some v) = G.degree v := by
  have hmem : u ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact huv.symm
  have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hmem⟩
  change ((stellarGraph G u v).neighborFinset (some v)).card = (G.neighborFinset v).card
  rw [neighborFinset_stellar_some_right G huv, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective α), Finset.card_erase_of_mem hmem]
  omega

lemma degree_stellar_some_of_common (G : SimpleGraph α) {u v x : α}
    (hx : G.Adj u x ∧ G.Adj v x) :
    (stellarGraph G u v).degree (some x) = G.degree x + 1 := by
  change ((stellarGraph G u v).neighborFinset (some x)).card = (G.neighborFinset x).card + 1
  rw [neighborFinset_stellar_some_of_common G hx, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective α)]

lemma degree_stellar_some_of_other (G : SimpleGraph α) {u v a : α}
    (hau : a ≠ u) (hav : a ≠ v) (ha : ¬(G.Adj u a ∧ G.Adj v a)) :
    (stellarGraph G u v).degree (some a) = G.degree a := by
  change ((stellarGraph G u v).neighborFinset (some a)).card = (G.neighborFinset a).card
  rw [neighborFinset_stellar_some_of_other G hau hav ha,
    Finset.card_image_of_injective _ (Option.some_injective α)]

lemma neighborFinset_stellar_none (G : SimpleGraph α) {u v x y : α}
    (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    (stellarGraph G u v).neighborFinset none = {some u, some v, some x, some y} := by
  ext a
  rw [mem_stellar_neighborFinset_none]
  cases a with
  | none => simp
  | some a =>
      simp only [Option.some.injEq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨w, rfl, huw, hvw⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hcommon a huw hvw with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨a, rfl, hx.1, hx.2⟩)
        · exact Or.inr (Or.inr ⟨a, rfl, hy.1, hy.2⟩)

lemma degree_stellar_none (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    (stellarGraph G u v).degree none = 4 := by
  change ((stellarGraph G u v).neighborFinset none).card = 4
  rw [neighborFinset_stellar_none G hx hy hcommon]
  refine Finset.card_eq_four.mpr ⟨some u, some v, some x, some y, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa using huv.ne
  · simpa using hx.1.ne
  · simpa using hy.1.ne
  · simpa using hx.2.ne
  · simpa using hy.2.ne
  · simpa using hxy

lemma degree_stellar_some_apply (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) (a : α) :
    (stellarGraph G u v).degree (some a) = G.degree a +
      (if a = x then 1 else 0) + (if a = y then 1 else 0) := by
  by_cases hax : a = x
  · subst a
    rw [degree_stellar_some_of_common G hx]
    simp [hxy]
  by_cases hay : a = y
  · subst a
    rw [degree_stellar_some_of_common G hy]
    simp [hax]
  by_cases hau : a = u
  · subst a
    rw [degree_stellar_some_left G huv]
    simp [hax, hay]
  by_cases hav : a = v
  · subst a
    rw [degree_stellar_some_right G huv]
    simp [hax, hay]
  have ha : ¬(G.Adj u a ∧ G.Adj v a) := by
    intro ha
    rcases hcommon a ha.1 ha.2 with h | h
    · exact hax h
    · exact hay h
  rw [degree_stellar_some_of_other G hau hav ha]
  simp [hax, hay]

lemma sum_degree_stellar_some (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    (∑ a : α, (stellarGraph G u v).degree (some a)) =
      (∑ a : α, G.degree a) + 2 := by
  simp_rw [degree_stellar_some_apply G huv hx hy hxy hcommon]
  simp only [Finset.sum_add_distrib]
  simp

lemma mem_four_of_stellarAdj_none (G : SimpleGraph α) {u v x y : α}
    (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y)
    {a : Option α} (ha : (stellarGraph G u v).Adj none a) :
    a = some u ∨ a = some v ∨ a = some x ∨ a = some y := by
  have ha' : a ∈ (stellarGraph G u v).neighborFinset none := by
    rw [SimpleGraph.mem_neighborFinset]
    exact ha
  rw [neighborFinset_stellar_none G hx hy hcommon] at ha'
  simpa using ha'

lemma not_triangle_of_stellarAdj_none (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (_hxy : x ≠ y) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y)
    {a b c : Option α}
    (ha : (stellarGraph G u v).Adj none a) (hb : (stellarGraph G u v).Adj none b)
    (hc : (stellarGraph G u v).Adj none c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habadj : (stellarGraph G u v).Adj a b)
    (hacadj : (stellarGraph G u v).Adj a c)
    (hbcadj : (stellarGraph G u v).Adj b c) : False := by
  have hyxadj : ¬G.Adj y x := fun h => hxyadj h.symm
  have ha4 := mem_four_of_stellarAdj_none G hx hy hcommon ha
  have hb4 := mem_four_of_stellarAdj_none G hx hy hcommon hb
  have hc4 := mem_four_of_stellarAdj_none G hx hy hcommon hc
  rcases ha4 with rfl | rfl | rfl | rfl <;>
    rcases hb4 with rfl | rfl | rfl | rfl <;>
    rcases hc4 with rfl | rfl | rfl | rfl <;>
    simp_all [stellarGraph, stellarAdj, hx.1, hx.2, hy.1, hy.2]

lemma cliqueFree_four_stellar (G : SimpleGraph α) {u v x y : α}
    (hG : G.CliqueFree 4) (huv : G.Adj u v)
    (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    (stellarGraph G u v).CliqueFree 4 := by
  intro s hs
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
    Finset.card_eq_four.mp hs.card_eq
  have hab' : (stellarGraph G u v).Adj a b := hs.isClique (by simp) (by simp) hab
  have hac' : (stellarGraph G u v).Adj a c := hs.isClique (by simp) (by simp) hac
  have had' : (stellarGraph G u v).Adj a d := hs.isClique (by simp) (by simp) had
  have hbc' : (stellarGraph G u v).Adj b c := hs.isClique (by simp) (by simp) hbc
  have hbd' : (stellarGraph G u v).Adj b d := hs.isClique (by simp) (by simp) hbd
  have hcd' : (stellarGraph G u v).Adj c d := hs.isClique (by simp) (by simp) hcd
  by_cases hn : none ∈ ({a, b, c, d} : Finset (Option α))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact not_triangle_of_stellarAdj_none G huv hx hy hxy hxyadj hcommon
        hab' hac' had' hbc hbd hcd hbc' hbd' hcd'
    · exact not_triangle_of_stellarAdj_none G huv hx hy hxy hxyadj hcommon
        hab'.symm hbc' hbd' hac had hcd hac' had' hcd'
    · exact not_triangle_of_stellarAdj_none G huv hx hy hxy hxyadj hcommon
        hac'.symm hbc'.symm hcd' hab had hbd hab' had' hbd'
    · exact not_triangle_of_stellarAdj_none G huv hx hy hxy hxyadj hcommon
        had'.symm hbd'.symm hcd'.symm hab hac hbc hab' hac' hbc'
  · have ha0 : a ≠ none := by
      intro h
      subst a
      exact hn (by simp)
    have hb0 : b ≠ none := by
      intro h
      subst b
      exact hn (by simp)
    have hc0 : c ≠ none := by
      intro h
      subst c
      exact hn (by simp)
    have hd0 : d ≠ none := by
      intro h
      subst d
      exact hn (by simp)
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp ha0
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hb0
    obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hc0
    obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.mp hd0
    have hab0 : a ≠ b := by simpa using hab
    have hac0 : a ≠ c := by simpa using hac
    have had0 : a ≠ d := by simpa using had
    have hbc0 : b ≠ c := by simpa using hbc
    have hbd0 : b ≠ d := by simpa using hbd
    have hcd0 : c ≠ d := by simpa using hcd
    have habG : G.Adj a b := ((stellarAdj_some_some G u v a b).mp hab').1
    have hacG : G.Adj a c := ((stellarAdj_some_some G u v a c).mp hac').1
    have hadG : G.Adj a d := ((stellarAdj_some_some G u v a d).mp had').1
    have hbcG : G.Adj b c := ((stellarAdj_some_some G u v b c).mp hbc').1
    have hbdG : G.Adj b d := ((stellarAdj_some_some G u v b d).mp hbd').1
    have hcdG : G.Adj c d := ((stellarAdj_some_some G u v c d).mp hcd').1
    apply hG {a, b, c, d}
    refine ⟨?_, Finset.card_eq_four.mpr ⟨a, b, c, d, hab0, hac0, had0, hbc0, hbd0, hcd0, rfl⟩⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> simp_all
    all_goals first
      | exact habG.symm
      | exact hacG.symm
      | exact hadG.symm
      | exact hbcG.symm
      | exact hbdG.symm
      | exact hcdG.symm

omit [Fintype α] in
lemma not_adj_of_two_common_of_cliqueFree_four (G : SimpleGraph α) {u v x y : α}
    (hG : G.CliqueFree 4) (huv : G.Adj u v)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxy : x ≠ y) : ¬G.Adj x y := by
  intro hxyadj
  apply hG {u, v, x, y}
  refine ⟨?_, Finset.card_eq_four.mpr
    ⟨u, v, x, y, huv.ne, hux.ne, huy.ne, hvx.ne, hvy.ne, hxy, rfl⟩⟩
  intro a ha b hb hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact (hne rfl).elim
    | exact huv
    | exact huv.symm
    | exact hux
    | exact hux.symm
    | exact huy
    | exact huy.symm
    | exact hvx
    | exact hvx.symm
    | exact hvy
    | exact hvy.symm
    | exact hxyadj
    | exact hxyadj.symm

lemma card_edgeFinset_stellar (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    (stellarGraph G u v).edgeFinset.card = G.edgeFinset.card + 3 := by
  have hsumH := SimpleGraph.sum_degrees_eq_twice_card_edges (stellarGraph G u v)
  have hsumG := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [Fintype.sum_option, degree_stellar_none G huv hx hy hxy hcommon,
    sum_degree_stellar_some G huv hx hy hxy hcommon] at hsumH
  omega

lemma card_edgeFinset_nestGraph (G : SimpleGraph α) {u v x y : α}
    (h : StellarEdgeData G v u x y) (k : ℕ) :
    (nestGraph G u v k).edgeFinset.card = G.edgeFinset.card + 3 * k := by
  induction k with
  | zero =>
      simp [nestGraph]
      rfl
  | succ k ih =>
      have hd := stellarEdgeData_nest G h k
      rcases hd with ⟨huv, hx, hy, hxy, hxyadj, hcommon⟩
      change (stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k)).edgeFinset.card =
        G.edgeFinset.card + 3 * (k + 1)
      rw [card_edgeFinset_stellar _ huv hx hy hxy hcommon, ih]
      ring

lemma cliqueFree_four_nestGraph (G : SimpleGraph α) {u v x y : α}
    (hG : G.CliqueFree 4) (h : StellarEdgeData G v u x y) (k : ℕ) :
    (nestGraph G u v k).CliqueFree 4 := by
  induction k with
  | zero => exact hG
  | succ k ih =>
      have hd := stellarEdgeData_nest G h k
      rcases hd with ⟨huv, hx, hy, hxy, hxyadj, hcommon⟩
      change (stellarGraph (nestGraph G u v k) (nestCurrent v k) (nestLift u k)).CliqueFree 4
      exact cliqueFree_four_stellar _ ih huv hx hy hxy hxyadj hcommon

lemma nestGraph_spec (G : SimpleGraph α) {u v x y : α}
    (hG : G.CliqueFree 4) (h : StellarEdgeData G v u x y) (k : ℕ) :
    Fintype.card (Nest α k) = Fintype.card α + k ∧
    (nestGraph G u v k).edgeFinset.card = G.edgeFinset.card + 3 * k ∧
    (nestGraph G u v k).CliqueFree 4 :=
  ⟨card_nest k, card_edgeFinset_nestGraph G h k, cliqueFree_four_nestGraph G hG h k⟩

end

end KiwiLean.S0696
