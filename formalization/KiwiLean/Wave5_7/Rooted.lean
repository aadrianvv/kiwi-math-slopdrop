import KiwiLean.Wave5_7.CoreCount

namespace KiwiLean.Wave5_7

/-- Rooted index-tree data; every nonroot vertex has one parent, at
strictly smaller depth. Maximal depth is an explicit finite bound. -/
structure RootedIndex (T : Type*) where
  root : T
  parent : T → T
  depth : T → ℕ
  height : ℕ
  depth_le : ∀ t, depth t ≤ height
  depth_parent : ∀ t ≠ root, depth (parent t) < depth t

open scoped Classical
variable {T : Type*}

structure RootedCore (D : RootedIndex T) where
  active : Finset T
  core : Finset T
  subset : core ⊆ active
  rootCore : D.root ∈ core
  parentActive : ∀ t ∈ active, t ≠ D.root → D.parent t ∈ active
  oneChild : ∀ t ∈ active, t ∉ core → ∃! c, c ∈ active ∧ c ≠ D.root ∧ D.parent c = t

namespace RootedCore
variable {D : RootedIndex T} (C : RootedCore D)

abbrev Core := ↥C.core
abbrev Active := ↥C.active

noncomputable def upCore (t : T) : C.Core :=
  if ht : t ∈ C.core then ⟨t,ht⟩ else upCore (D.parent t)
termination_by D.depth t
decreasing_by exact D.depth_parent t (fun h => ht (h.symm ▸ C.rootCore))

theorem upCore_eq_of_core {t : T} (ht : t ∈ C.core) : C.upCore t = (⟨t,ht⟩ : C.Core) := by
  rw [upCore,dite_eq_left ht]

theorem upCore_eq_parent {t : T} (ht : t ∉ C.core) : C.upCore t = C.upCore (D.parent t) := by
  rw [upCore,dite_eq_right ht]

noncomputable def firstActive (t : T) : C.Active :=
  if ht : t ∈ C.active then ⟨t,ht⟩ else firstActive (D.parent t)
termination_by D.depth t
decreasing_by exact D.depth_parent t (fun h => ht (h.symm ▸ C.subset C.rootCore))

theorem firstActive_of_mem {t : T} (ht : t ∈ C.active) :
    C.firstActive t = (⟨t,ht⟩ : C.Active) := by
  rw [firstActive,dite_eq_left ht]

theorem firstActive_parent {t : T} (ht : t ∉ C.active) :
    C.firstActive t = C.firstActive (D.parent t) := by
  rw [firstActive,dite_eq_right ht]

noncomputable def child (a : C.Active) (ha : a.val ∉ C.core) : C.Active :=
  ⟨Classical.choose (C.oneChild a a.property ha).exists,
    (Classical.choose_spec (C.oneChild a a.property ha).exists).1⟩

theorem child_ne_root (a : C.Active) (ha : a.val ∉ C.core) :
    (C.child a ha).val ≠ D.root :=
  (Classical.choose_spec (C.oneChild a a.property ha).exists).2.1

theorem child_parent (a : C.Active) (ha : a.val ∉ C.core) :
    D.parent (C.child a ha).val = a.val :=
  (Classical.choose_spec (C.oneChild a a.property ha).exists).2.2

theorem child_eq (a b : C.Active) (ha : a.val ∉ C.core) (hbr : b.val ≠ D.root)
    (hb : D.parent b.val = a.val) : C.child a ha = b := by
  exact Subtype.ext ((C.oneChild a a.property ha).unique
    ⟨(C.child a ha).property,C.child_ne_root a ha,C.child_parent a ha⟩ ⟨b.property,hbr,hb⟩)

theorem child_depth (a : C.Active) (ha : a.val ∉ C.core) :
    D.depth a.val < D.depth (C.child a ha).val := by
  have H := D.depth_parent _ (C.child_ne_root a ha)
  rwa [C.child_parent a ha] at H

noncomputable def downCore (a : C.Active) : C.Core :=
  if ha : a.val ∈ C.core then ⟨a.val,ha⟩ else downCore (C.child a ha)
termination_by D.height - D.depth a.val
decreasing_by
  have h := C.child_depth a ha
  have h' := D.depth_le (C.child a ha).val
  omega

theorem downCore_of_mem (a : C.Active) (ha : a.val ∈ C.core) :
    C.downCore a = (⟨a.val,ha⟩ : C.Core) := by
  rw [downCore,dite_eq_left ha]

theorem downCore_eq_child (a : C.Active) (ha : a.val ∉ C.core) :
    C.downCore a = C.downCore (C.child a ha) := by
  rw [downCore,dite_eq_right ha]

theorem bridge_up (a : C.Active) (ha : a.val ∉ C.core) :
    C.upCore (D.parent (C.downCore a).val) = C.upCore a.val := by
  let b := C.child a ha
  have hb : D.parent b.val = a.val := C.child_parent a ha
  rw [C.downCore_eq_child a ha]
  by_cases h : b.val ∈ C.core
  · rw [C.downCore_of_mem b h, hb]
  · change C.upCore (D.parent (C.downCore b).val) = C.upCore a.val
    rw [bridge_up b h,C.upCore_eq_parent h,hb]
termination_by D.height - D.depth a.val
decreasing_by
  have h := C.child_depth a ha
  have h' := D.depth_le (C.child a ha).val
  omega

abbrev Colour := C.Core ⊕ C.Core ⊕ C.Core

noncomputable def colour (t : T) : C.Colour :=
  if ht : t ∈ C.core then .inl ⟨t,ht⟩ else
    let a := C.firstActive t
    if ha : a.val ∈ C.core then .inr (.inl ⟨a.val,ha⟩)
    else .inr (.inr (C.downCore a))

noncomputable def boundary : C.Colour → Finset T
  | .inl t | .inr (.inl t) => {t.val}
  | .inr (.inr t) => {t.val, (C.upCore (D.parent t.val)).val}

theorem core_coloured (t : T) (ht : t ∈ C.core) :
    C.colour t = .inl ⟨t,ht⟩ := by rw [colour,dite_eq_left ht]

theorem colour_of_active_noncore (t : T) (ht : t ∈ C.active) (hc : t ∉ C.core) :
    C.colour t = .inr (.inr (C.downCore ⟨t,ht⟩)) := by
  rw [colour,dite_eq_right hc,C.firstActive_of_mem ht,dite_eq_right hc]

theorem colour_inactive_eq_parent_of_noncore (t : T) (ht : t ∉ C.active)
    (hp : D.parent t ∉ C.core) : C.colour t = C.colour (D.parent t) := by
  have htc : t ∉ C.core := fun hc => ht (C.subset hc)
  rw [colour,dite_eq_right htc, C.firstActive_parent ht,colour,dite_eq_right hp]

theorem colour_inactive_parent_core (t : T) (ht : t ∉ C.active)
    (hp : D.parent t ∈ C.core) : C.colour t = .inr (.inl ⟨D.parent t,hp⟩) := by
  have htc : t ∉ C.core := fun hc => ht (C.subset hc)
  rw [colour,dite_eq_right htc,C.firstActive_parent ht,C.firstActive_of_mem (C.subset hp),
    dite_eq_left hp]

#print axioms bridge_up
end RootedCore
end KiwiLean.Wave5_7
