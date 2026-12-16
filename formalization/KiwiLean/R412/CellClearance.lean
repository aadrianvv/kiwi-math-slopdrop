import KiwiLean.R412.WallDepth

/-!
# R412: the raw bump and one common mark per label

Only the cell containing a point can have positive clearance there.
If a label meets more than one cell, all clearances are bounded by
its diameter; mark from zero to the largest clearance. If a label
meets just one cell use that cell's observed interval. These marks
include every varying interval for every color of the partition.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold

structure Patch (X Y : Type*) where
  carrier : Finset X
  region : Finset X
  blocked : Finset X
  color : X → Y
  metric : PseudoMetricSpace X
  previous : PseudoMetricSpace X
  profile : PseudoMetricSpace X

namespace Patch

variable {X Y : Type*} (P : Patch X Y) {θ : ℝ} {x y : X}

def inside := P.carrier ∩ P.region

def fence (j : Y) := P.inside.filter fun x => P.color x ≠ j ∨ x ∈ P.blocked

def raw (θ : ℝ) (j : Y) (x : X) := wall P.metric (P.fence j) θ x

def own (θ : ℝ) (x : X) := P.raw θ (P.color x) x

theorem raw_zero (hθ : 0 ≤ θ) (hx : x ∈ P.inside) {j : Y}
    (h : P.color x ≠ j ∨ x ∈ P.blocked) : P.raw θ j x = 0 :=
  wall_zero hθ (mem_filter.mpr ⟨hx,h⟩)

theorem raw_nn (hθ : 0 ≤ θ) (j : Y) (x : X) : 0 ≤ P.raw θ j x := wall_nn hθ

theorem own_nn (hθ : 0 ≤ θ) (x : X) : 0 ≤ P.own θ x := wall_nn hθ

theorem own_bound (θ : ℝ) (hy : y ∈ P.inside) (hc : P.color y ≠ P.color x) :
    P.own θ x ≤ pdist P.metric x y :=
  wall_at (mem_filter.mpr ⟨hy,Or.inl hc⟩)

theorem raw_pos (hθ : 0 ≤ θ) (hx : x ∈ P.inside) {j : Y} (h : 0 < P.raw θ j x) :
    P.color x = j ∧ x ∉ P.blocked := by
  by_contra! h'
  apply h.ne'
  apply P.raw_zero hθ hx
  exact or_iff_not_imp_left.mpr fun hn => h' (not_not.mp hn)

def uniform (F : Finset X) := ∀ x ∈ F, ∀ y ∈ F, P.color x = P.color y

def lower (z : X) (F : Finset X) (θ : ℝ) :=
  if P.uniform F then low z F (P.own θ) else 0

def upper (z : X) (F : Finset X) (θ : ℝ) := high z F (P.own θ)

variable {F : Finset X}

theorem ordered (z : X) (hθ : 0 ≤ θ) (F : Finset X) :
    P.lower z F θ ≤ P.upper z F θ := by
  unfold lower upper
  split
  · exact low_high ..
  · rename_i hn
    unfold uniform at hn
    push Not at hn
    obtain ⟨x,hx,_⟩ := hn
    exact (P.own_nn hθ x).trans (le_high _ _ hx)

theorem mark_covers (z : X) (hθ : 0 ≤ θ) (hf : F ⊆ P.inside) (hx : x ∈ F) (hy : y ∈ F)
    {j : Y} (hd : P.raw θ j x < P.raw θ j y) :
    P.lower z F θ ≤ P.raw θ j x ∧ P.raw θ j y ≤ P.upper z F θ := by
  have hh := (P.raw_pos hθ (hf hy) ((P.raw_nn hθ _ x).trans_lt hd)).1
  subst j
  refine ⟨?_,le_high z (P.own θ) hy⟩
  unfold lower
  split
  · rename_i hu
    rw [← hu x hx y hy]
    exact low_le z (P.own θ) hx
  · exact P.raw_nn hθ _ _

theorem mark_width (z : X) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hf : F ⊆ P.inside) (hw : ∀ x ∈ F, ∀ y ∈ F, pdist P.metric x y ≤ d) :
    P.upper z F θ - P.lower z F θ ≤ d := by
  unfold lower upper
  split
  · rename_i hu
    rw [← osc_eq]
    apply osc_le hd
    intro x hx y hy
    unfold own
    rw [hu x hx y hy]
    exact (le_abs_self _).trans ((wall_lip _ _ _ _ _).trans (hw _ hx _ hy))
  · rename_i hn
    unfold uniform at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,hxy⟩ := hn
    obtain ⟨v,hv,he⟩ := high_realized z (P.own θ) (show F.Nonempty from ⟨x,hx⟩)
    rw [he,sub_zero]
    by_cases h : P.color x = P.color v
    · exact (P.own_bound θ (hf hy) (fun hh => hxy (h.trans hh.symm))).trans (hw _ hv _ hy)
    · exact (P.own_bound θ (hf hx) h).trans (hw _ hv _ hx)

end Patch

end KiwiLean.R412.Bump
