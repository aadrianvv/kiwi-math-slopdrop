import KiwiLean.R552.FacesPair

/-!
# Canonical majority classes and their opposite involution

A representative is used only to define an opposite. A common-neighbor
witness proves that any good vertex facing any row of a class yields
exactly that opposite class.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def regularSet (d : ℕ) := univ.filter (Good G d)
def classes (d : ℕ) := (regularSet G d).image (group G d)
abbrev Class (d : ℕ) := ↥(classes G d)

@[simp] lemma mem_regularSet {a : V} : a ∈ regularSet G d ↔ Good G d a := by
  simp [regularSet]

lemma class_of {a : V} (ha : Good G d a) : group G d a ∈ classes G d :=
  mem_image.mpr ⟨a,(mem_regularSet G).mpr ha,rfl⟩

def color (a : V) (ha : Good G d a) : Class G d := ⟨group G d a,class_of G ha⟩

lemma exists_rep (C : Class G d) : ∃ a : V, Good G d a ∧ group G d a = C.1 := by
  obtain ⟨a,ha,he⟩ := mem_image.mp C.2
  exact ⟨a,(mem_regularSet G).mp ha,he⟩

def rep (C : Class G d) : V := (exists_rep G C).choose
lemma rep_good (C : Class G d) : Good G d (rep G C) := (exists_rep G C).choose_spec.1
lemma group_rep (C : Class G d) : group G d (rep G C) = C.1 := (exists_rep G C).choose_spec.2
lemma color_rep (C : Class G d) : color G _ (rep_good G C) = C := Subtype.ext (group_rep G C)

variable {G}

namespace Small

variable (h : Small G d)
include h

lemma self_mem {a : V} (ha : Good G d a) : a ∈ group G d a :=
  (mem_group G).mpr ⟨cut_self G h.regular h.pos a,ha⟩

lemma group_eq_iff {a b : V} (ha : Good G d a) (hb : Good G d b) :
    group G d a = group G d b ↔ b ∈ cut G d a := by
  refine ⟨fun he => ((mem_group G).mp (he.symm ▸ h.self_mem hb)).1,fun hab => ?_⟩
  ext w
  rw [mem_group,mem_group]
  exact ⟨fun ⟨haw,hw⟩ => ⟨cut_trans G h.regular h.pos hb ha hw ((cut_comm G).mp hab) haw,hw⟩,
    fun ⟨hbw,hw⟩ => ⟨cut_trans G h.regular h.pos ha hb hw hab hbw,hw⟩⟩

lemma color_eq_iff {a b : V} (ha : Good G d a) (hb : Good G d b) :
    color G a ha = color G b hb ↔ b ∈ cut G d a :=
  Subtype.ext_iff.trans (h.group_eq_iff ha hb)

lemma common_witness {a b : V} (ha : Good G d a) (hb : Good G d b)
    (he : group G d a = group G d b) :
    ∃ w, Faces G d a w ∧ Faces G d b w := by
  have hh := (mem_cut G).mp ((h.group_eq_iff ha hb).mp he)
  obtain ⟨w,_,hw⟩ := h.witness ha hb inter_subset_left inter_subset_right hh
  exact ⟨w,hw⟩

lemma facing_unique {a b u v : V} (ha : Good G d a) (hb : Good G d b)
    (he : group G d a = group G d b) (hu : Faces G d a u) (hv : Faces G d b v) :
    color G u hu.1 = color G v hv.1 := by
  obtain ⟨w,ha',hb'⟩ := h.common_witness ha hb he
  exact ((h.color_eq_iff hu.1 ha'.1).mpr (h.same_cut ha hu ha')).trans
    ((h.color_eq_iff hb'.1 hv.1).mpr (h.same_cut hb hb' hv))

lemma exists_facing (C : Class G d) : ∃ w, Faces G d (rep G C) w := by
  obtain ⟨w,hw,_⟩ := h.common_witness (rep_good G C) (rep_good G C) rfl
  exact ⟨w,hw⟩

def opposite (C : Class G d) : Class G d :=
  color G _ (h.exists_facing C).choose_spec.1

lemma opposite_facing {a w : V} (ha : Good G d a) (hw : Faces G d a w) :
    h.opposite (color G a ha) = color G w hw.1 :=
  h.facing_unique (rep_good G (color G a ha)) ha (group_rep G (color G a ha))
    (h.exists_facing _).choose_spec hw

lemma opposite_ne (C : Class G d) : h.opposite C ≠ C := by
  intro he
  have hc := (h.color_eq_iff (rep_good G C) (h.exists_facing C).choose_spec.1).mp
    ((color_rep G C).trans he.symm)
  exact h.distinct_cut (rep_good G C) (h.exists_facing C).choose_spec hc

lemma opposite_involutive : Function.Involutive h.opposite := by
  intro C
  let w := (h.exists_facing C).choose
  have hw : Faces G d (rep G C) w := (h.exists_facing C).choose_spec
  have hh := faces_overlap G h.regular hw
  obtain ⟨b,hb,hb',_⟩ := h.witness hw.1 hw.1
    (S := G.neighborFinset w ∩ cut G d (rep G C)) inter_subset_left inter_subset_left (by linarith)
  change h.opposite (color G w hw.1) = C
  rw [h.opposite_facing hw.1 hb']
  exact ((h.color_eq_iff (rep_good G C) hb'.1).mpr (mem_inter.mp hb).2).symm.trans (color_rep G C)

#print axioms opposite_involutive
#print axioms opposite_ne
end Small
end KiwiLean.R552.Rounding
