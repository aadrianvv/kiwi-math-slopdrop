module

public import KiwiLean.R420.PolyGraph
import Mathlib.Tactic.Linarith

public section

/-! # A separating flat is a hyperplane

If two vertices outside a flat have different labels, no linear form
vanishing on the flat can be positive at both. Perturbing such a form
shows that evaluation at either vertex is injective on the space of
forms vanishing on the flat. This avoids any hyperplane-section or
dimension count.
-/
namespace KiwiLean.R420
open Filter Topology
set_option autoImplicit false

variable {V Y : Type*} {B : Submodule ℝ (V → ℝ)} {adj : V → V → Prop}
    {C : V → Prop} {y : V → Y}

/-- Base rows vanishing on the designated vertices. -/
@[expose] def FlatForms (B : Submodule ℝ (V → ℝ)) (C : V → Prop) : Submodule ℝ (V → ℝ) where
  carrier := {b | b ∈ B ∧ ∀ v, C v → b v = 0}
  zero_mem' := ⟨B.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun a b => ⟨B.add_mem a.1 b.1,fun v h => by rw [Pi.add_apply,a.2 v h,b.2 v h,add_zero]⟩
  smul_mem' := fun c _ a => ⟨B.smul_mem c a.1,fun v h => by rw [Pi.smul_apply,a.2 v h,smul_zero]⟩

@[expose] def Flat (B : Submodule ℝ (V → ℝ)) (C : V → Prop) :=
  ∀ v, ¬ C v → ∃ b ∈ FlatForms B C, b v ≠ 0

@[expose] def Labelled (adj : V → V → Prop) (C : V → Prop) (y : V → Y) :=
  ∀ v w, ¬ C v → ¬ C w → adj v w → y v = y w

namespace PolyGraph
variable [Fintype V] (P : PolyGraph B adj) (flat : Flat B C)
    (label : Labelled adj C y) {u v w : V} {b : V → ℝ}

omit [Fintype V] in
theorem _root_.KiwiLean.R420.Flat.orient (a : Flat B C) (out : ¬ C u) :
    ∃ h ∈ FlatForms B C, 0 < h u := by
  obtain ⟨f,hf,ne⟩ := a _ out
  rcases ne.lt_or_gt with h|h
  · exact ⟨-f,(FlatForms B C).neg_mem hf,neg_pos.mpr h⟩
  exact ⟨f,hf,h⟩

include P label in
theorem agree (hb : b ∈ FlatForms B C) (hu : 0 < b u) (hv : 0 < b v) :
    y u = y v :=
  P.positive hb.1 y (fun i j hi hj => label i j
    (fun h => hi.ne' (hb.2 i h)) (fun h => hj.ne' (hb.2 j h))) _ _ hu hv

include P flat label in
private theorem zero_pair (out : ¬ C u) (diff : y u ≠ y v)
    (hb : b ∈ FlatForms B C) (hz : b u = 0) : b v = 0 := by
  obtain ⟨h,hh,hu⟩ := flat.orient out
  have bound (g : V → ℝ) (hg : g ∈ FlatForms B C) (zero : g u = 0) : g v ≤ 0 := by
    by_contra! pos
    have e : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 0 < g v + t * h v :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using pos)
    obtain ⟨t,a,c⟩ := ((e.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    apply diff
    apply P.agree label ((FlatForms B C).add_mem hg ((FlatForms B C).smul_mem t hh)) _ a
    rw [Pi.add_apply,zero,zero_add]
    exact mul_pos c hu
  exact le_antisymm (bound b hb hz)
    (neg_nonpos.mp (bound (-b) ((FlatForms B C).neg_mem hb) (by rw [Pi.neg_apply,hz,neg_zero])))

include P flat label in
theorem unique (ou : ¬ C u) (ov : ¬ C v) (diff : y u ≠ y v)
    (hb : b ∈ FlatForms B C) (hz : b u = 0) : b = 0 := by
  funext w
  by_cases e : y u = y w
  · have z := P.zero_pair flat label ou diff hb hz
    exact P.zero_pair flat label ov (e ▸ Ne.symm diff) hb z
  exact P.zero_pair flat label ou e hb hz

include P flat label in
theorem separates (ou : ¬ C u) (ov : ¬ C v) (diff : y u ≠ y v)
    (hb : b ∈ FlatForms B C) (hu : 0 < b u) (ow : ¬ C w) : b w ≠ 0 := by
  intro zero
  have e : b = 0 := by
    by_cases h : y u = y w
    · exact P.unique flat label ow ov (h ▸ diff) hb zero
    exact P.unique flat label ow ou (Ne.symm h) hb zero
  exact hu.ne' (congrFun e _)

include P flat label in
theorem proportional (ou : ¬ C u) (ov : ¬ C v) (diff : y u ≠ y v)
    (hb : b ∈ FlatForms B C) (hu : 0 < b u) {f : V → ℝ} (hf : f ∈ FlatForms B C) :
    ∃ c : ℝ, f = c • b := by
  refine ⟨f u / b u,sub_eq_zero.mp ?_⟩
  apply P.unique flat label ou ov diff ((FlatForms B C).sub_mem hf
    ((FlatForms B C).smul_mem _ hb))
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hu.ne',sub_self]

#print axioms proportional
end PolyGraph
end KiwiLean.R420
