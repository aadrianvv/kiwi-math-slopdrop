import KiwiLean.R412.WindowBudget
import KiwiLean.R412.CourseReorder
import KiwiLean.R412.AnchorOrder

/-!
# R412: installing the selected orders on the host courses

A net of anchors and the same-edge inverse bound place every group in
one anchor ball. A singleton junction needs no anchor or tour. Reorder
all groups at once, retaining the very same groups and crossing paths.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Markers

variable {X J I E : Type*} {B Z : Type} [Fintype X] [Fintype E]
  (R : Scheme X J I B Z E) (Y : Temporary X E) (a : ℕ)

def Tours : Prop :=
  ∀ {S : Finset X} (j : J), (∀ x ∈ S, 2 * R.graph.dist (R.anchor j) x ≤ R.radius) →
    ∀ (f : E) (z : X), Y.onEdge f z →
    (∀ y ∈ S, Y.onEdge f y ∧ |Y.pos f y - Y.pos f z| ≤ 4*R.U) →
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ variation R.graph l ≤ R.binBudget a

variable {R Y a}

omit [Fintype E] in
lemma group_anchor (hg : R.graph.Connected)
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    {C : Course X} (b : C.Binned R.U) (h : C.Local R.graph R.U ((R.Δ:ℝ)*R.D))
    {i : ℕ} (hi : i < C.n) :
    ∃ j, ∀ x ∈ C.group i, 2 * R.graph.dist (R.anchor j) x ≤ R.radius := by
  let z := (C.group i).head (C.filled i hi)
  have hz : C.atGroup i z := ⟨hi,List.head_mem (C.filled i hi)⟩
  obtain ⟨j,hj⟩ := hc z
  refine ⟨j,fun x hx => ?_⟩
  have hx' : C.atGroup i x := ⟨hi,hx⟩
  have ht := h z hz.mem x hx'.mem (abs_le.mpr (by
    constructor <;> linarith [b.width i z x hz hx',b.width i x z hx' hz,R.U_nonneg]))
  have ha : 2 * gd R.graph (R.anchor j) x ≤ (R.radius:ℝ) := by
    rw [R.radius_eq]
    linarith [gd_tri hg (R.anchor j) z x, show 0 ≤ (R.Δ:ℝ)*R.D by positivity]
  unfold gd at ha
  exact_mod_cast ha

theorem Tours.install (h : R.Tours Y a) (hg : R.graph.Connected)
    (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (C : E → Course X)
    (hm : ∀ e x, x ∈ (C e).order → Y.onEdge e x)
    (hp : ∀ e x, x ∈ (C e).order → (C e).pos x = Y.pos e x)
    (b : ∀ e, (C e).Binned R.U) (t : ∀ e, (C e).Traversal R.U)
    (loc : ∀ e, (C e).Local R.graph R.U ((R.Δ:ℝ)*R.D)) (hn : ∀ e, (C e).order.Nodup) :
    ∃ D : E → Course X, (∀ e, (C e).Reordered (D e)) ∧
      Nonempty (RoutingData R.graph D R.U ((R.Δ:ℝ)*R.D) (R.binBudget a)) := by
  classical
  refine assemble_orders C b t loc hn ?_
  intro e i hi
  let u := (C e).group i
  have hu : u.Nodup := (hn e).sublist ((C e).group_infix hi).sublist
  by_cases hs : u.length ≤ 1
  · refine ⟨u,.refl _,?_⟩
    suffices he : variation R.graph u = 0 by rw [he]; exact R.binBudget_nonneg a
    cases hu' : u with
    | nil => rfl
    | cons x l =>
      have : l = [] := by simpa [hu'] using hs
      subst l
      rfl
  obtain ⟨j,hj⟩ := group_anchor hg hc (b e) (loc e) hi
  let z := u.head ((C e).filled i hi)
  have hz : (C e).atGroup i z := ⟨hi,List.head_mem ((C e).filled i hi)⟩
  have hb (x : X) (hx : x ∈ u.toFinset) :
      Y.onEdge e x ∧ |Y.pos e x - Y.pos e z| ≤ 4 * R.U := by
    have hx' : (C e).atGroup i x := ⟨hi,List.mem_toFinset.mp hx⟩
    refine ⟨hm _ _ hx'.mem,?_⟩
    rw [← hp _ _ hx'.mem,← hp _ _ hz.mem]
    exact abs_le.mpr (by
      constructor <;> linarith [(b e).width i x z hx' hz,(b e).width i z x hz hx'])
  obtain ⟨l,hl,he,hv⟩ := h (S := u.toFinset) j (fun x hx => hj x (List.mem_toFinset.mp hx))
    e z (hm _ _ hz.mem) hb
  exact ⟨l,(List.perm_ext_iff_of_nodup hu hl).mpr (fun x =>
    List.mem_toFinset.symm.trans (he x).symm),hv⟩

#print axioms Tours.install
end KiwiLean.R412.Routing.Scheme
