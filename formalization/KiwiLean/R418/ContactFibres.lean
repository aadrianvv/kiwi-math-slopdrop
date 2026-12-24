import KiwiLean.R418.CanonicalSetAnchor

/-!
# Fibres of the unique real address

For an infinite indiscernible set A, put a real point y in the fibre
at a if naming y breaks A and deleting a restores indiscernibility.
These fibres are disjoint. A swap of two entries can be performed
while fixing any finite set disjoint from both fibres.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset Filter StronglyMinimalAction

variable {α : Type*} {G : Subgroup (Equiv.Perm α)} {A B : Set α} {a b y : α}

/-- A stable action with finite normalized lower tuple rate. -/
structure Tame (G : Subgroup (Equiv.Perm α)) : Prop where
  oligo : ∀ n, Finite (TupleOrbits G α n)
  low : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤
  stable : TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α)

structure Row (G : Subgroup (Equiv.Perm α)) (A : Set α) : Prop where
  large : A.Infinite
  ind : SetIndiscernible G A ∅

def fibre (G : Subgroup (Equiv.Perm α)) (A : Set α) (a : α) : Set α :=
  {y | a ∈ A ∧ ¬SetIndiscernible G A {y} ∧ SetIndiscernible G (A \ {a}) {y}}

theorem SetIndiscernible.weaken {D : Finset α} (ind : SetIndiscernible G A D) (le : B ⊆ A) :
    SetIndiscernible G B D := by
  let i : B ↪ A := ⟨Set.inclusion le,Set.inclusion_injective le⟩
  exact fun n p q => ind n (p.trans i) (q.trans i)

theorem SetIndiscernible.swap {D : Finset α} (ind : SetIndiscernible G A D)
    (ha : a ∈ A) (hb : b ∈ A) :
    ∃ g : G, Fixes G D g ∧ g.val a = b ∧ g.val b = a := by
  classical
  let t := Equiv.swap (⟨a,ha⟩ : A) ⟨b,hb⟩
  let S : Finset α := {a,b}
  have sub : ∀ z ∈ S, z ∈ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · exact mem_singleton.mp hz ▸ hb
  let i : S ↪ A := ⟨fun z => ⟨z.val,sub _ z.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun t : A => t.val) h)⟩
  obtain ⟨g,hg,fg,mv⟩ := set_indisc_index ind i (i.trans t.toEmbedding)
  exact ⟨⟨g,hg⟩,fg,(mv ⟨a,mem_insert_self _ _⟩).trans
    (congrArg Subtype.val (Equiv.swap_apply_left (⟨a,ha⟩ : A) ⟨b,hb⟩)),
    (mv ⟨b,mem_insert_of_mem (mem_singleton_self _)⟩).trans
      (congrArg Subtype.val (Equiv.swap_apply_right (⟨a,ha⟩ : A) ⟨b,hb⟩))⟩

theorem Row.self (row : Row G A) (ha : a ∈ A) : a ∈ fibre G A a := by
  classical
  obtain ⟨b,hb,ne⟩ := row.large.exists_notMem_finset {a}
  refine ⟨ha,fun bad => ?_,?_⟩
  · obtain ⟨g,fg,ab,_⟩ := bad.swap ha hb
    exact ne (mem_singleton.mpr (ab.symm.trans (fg _ (mem_singleton_self _))))
  · simpa using set_indisc_outside_internal_names G A ∅ {a} row.ind
      (fun z hz => mem_singleton.mp hz ▸ ha)

private theorem restores (ha : a ∈ A) :
    SetIndiscernible G (A \ {a}) {y} ↔ DeleteRestores G A {y} ⟨a,ha⟩ := by
  constructor
  · intro h n p q hp hq
    let lift (r : Fin n ↪ A) (hr : ∀ i, r i ≠ ⟨a,ha⟩) : Fin n ↪ (A \ {a} : Set α) :=
      ⟨fun i => ⟨(r i).val,(r i).property,fun e => hr i (Subtype.ext e)⟩,
        fun _ _ e => r.injective (Subtype.ext (congrArg (fun t : (A \ {a} : Set α) => t.val) e))⟩
    exact h n (lift p hp) (lift q hq)
  · intro h n p q
    let i : (A \ {a} : Set α) ↪ A := ⟨fun z => ⟨z.val,z.property.1⟩,
      fun _ _ e => Subtype.ext (congrArg (fun t : A => t.val) e)⟩
    exact h n (p.trans i) (q.trans i)
      (fun t e => (p t).property.2 (congrArg Subtype.val e))
      (fun t e => (q t).property.2 (congrArg Subtype.val e))

variable [Countable α] [Infinite α] [DecidableEq α]

omit [Countable α] in
theorem Tame.unique (H : Tame G) (row : Row G A)
    (h : y ∈ fibre G A a) (k : y ∈ fibre G A b) : a = b := by
  let _ := row.large.to_subtype
  exact congrArg Subtype.val (finite_rate_unique_indiscernible_anchor G H.oligo H.low A ∅
    row.ind y h.2.1 ((restores h.1).mp h.2.2) ((restores k.1).mp k.2.2))

theorem Tame.break (H : Tame G) (row : Row G A)
    (h : ¬SetIndiscernible G A {y}) : ∃ a, y ∈ fibre G A a := by
  let _ := row.large.to_subtype
  obtain ⟨a,ha,_⟩ := unique_anchor_of_breaking G H.oligo H.low H.stable A ∅ row.ind y h
  exact ⟨a.val,a.property,h,(restores a.property).mpr ha⟩

theorem Tame.free (H : Tame G) (row : Row G A) (ha : a ∈ A) (hb : b ∈ A) (D : Finset α)
    (avoid : ∀ y ∈ D, y ∉ fibre G A a ∧ y ∉ fibre G A b) :
    ∃ g : G, Fixes G D g ∧ g.val a = b ∧ g.val b = a := by
  classical
  have one (y : D) : ∃ c : α, c ≠ a ∧ c ≠ b ∧ SetIndiscernible G (A \ {c}) {y.val} := by
    by_cases ok : SetIndiscernible G A {y.val}
    · obtain ⟨c,_,off⟩ := row.large.exists_notMem_finset {a,b}
      simp only [mem_insert,mem_singleton,not_or] at off
      exact ⟨c,off.1,off.2,ok.weaken Set.sdiff_subset⟩
    · obtain ⟨c,hc⟩ := H.break row ok
      exact ⟨c,fun e => (avoid _ y.property).1 (e ▸ hc),
        fun e => (avoid _ y.property).2 (e ▸ hc),hc.2.2⟩
  choose c ca cb good using one
  let B := A \ Set.range c
  let _ := (row.large.sdiff (Set.finite_range c)).to_subtype
  have ind : SetIndiscernible G B D := by
    apply finite_rate_joint_set_indiscernibility G B H.oligo H.low
      (row.ind.weaken Set.sdiff_subset)
    intro z hz
    exact (good ⟨z,hz⟩).weaken (fun _ hw => ⟨hw.1,fun e => hw.2 ⟨_,Eq.symm e⟩⟩)
  exact ind.swap ⟨ha,fun ⟨z,e⟩ => ca z e⟩ ⟨hb,fun ⟨z,e⟩ => cb z e⟩

#print axioms Tame.free

end KiwiLean.R418.CanonicalLayers
