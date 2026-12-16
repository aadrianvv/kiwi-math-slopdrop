import KiwiLean.R412.CommonGap

/-!
# R412: the observable projections of the edge geodesics

Each track is a walk in the augmented graph, not in an infinite
cover. Check only its length against the ruler and its support.
The ruler must be calibrated along the entire walk by the local
Lipschitz test, hence it bounds the ordinary distance between
any two points on this walk. Every tag change uses this track's
own link. These properties work even for a rejected host guess.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}

private theorem walk_lip {X : Type*} {G : SimpleGraph X} {a b : X} (p : G.Walk a b)
    (f : X → ℝ) (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → |f x-f y| ≤ 1) :
    f b - f a ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a v b ha p ih =>
    rw [SimpleGraph.Walk.support_cons] at h
    have hu := h v (List.mem_cons_of_mem _ p.start_mem_support) a (by simp) ha.symm
    have hv := ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [SimpleGraph.Walk.length_cons,Nat.cast_succ]
    linarith [(abs_le.mp hu).2]

private theorem walk_speed {X : Type*} {G : SimpleGraph X} (hg : G.Connected) {a b : X} (p : G.Walk a b)
    (f : X → ℝ) (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → |f x-f y| ≤ 1)
    (hl : (p.length:ℝ) = f b - f a) :
    (∀ x ∈ p.support, gd G a x ≤ f x-f a) ∧
    ∀ x ∈ p.support, ∀ y ∈ p.support, gd G x y ≤ |f x-f y| := by
  induction p with
  | nil => simp
  | @cons a v b ha p ih =>
    rw [SimpleGraph.Walk.support_cons] at h ⊢
    rw [SimpleGraph.Walk.length_cons,Nat.cast_succ] at hl
    have hu := h v (List.mem_cons_of_mem _ p.start_mem_support) a (by simp) ha.symm
    have ht (x : X) (hx : x ∈ p.support) (y : X) (hy : y ∈ p.support) :=
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hv := walk_lip p f ht
    have hh := (abs_le.mp hu).2
    obtain ⟨h₁,h₂⟩ := ih ht (by linarith)
    have he (x : X) (hx : x ∈ p.support) : gd G a x ≤ f x - f a := by
      linarith [gd_tri hg a v x,h₁ x hx,gd_adj ha]
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp
      exact he _ hx
    intro x hx y hy
    rcases List.mem_cons.mp hx with hx'|hx' <;> rcases List.mem_cons.mp hy with hy'|hy'
    · simp [hx',hy']
    · rw [hx']
      exact (he _ hy').trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [hy',gd_sym]
      exact (he _ hx').trans (le_abs_self _)
    exact h₂ _ hx' _ hy'

structure Tracks (R : Scheme X J I B L E) where
  walk : ∀ e, R.graph.Walk (R.ruler e).left (R.ruler e).right
  m : ∀ e, ((walk e).length:ℝ) = (R.ruler e).ρ (R.ruler e).right
  supported : ∀ e x, x ∈ (walk e).support → x ∈ R.support e
  cover : ∀ x, ∃ e, R.plan.incident x e ∧ ∃ z ∈ (walk e).support, gd R.graph x z ≤ 5*R.D
  start : ∀ c e, e ∈ R.plan.short c → R.aux (R.ruler e).left ∧ R.atlas.tag (R.ruler e).left = c
  cluster : ∀ u v, R.aux u → R.aux v → R.atlas.tag u = R.atlas.tag v → gd R.graph u v ≤ R.D

namespace Tracks

variable (P : R.Tracks) (H : R.LocalTests) {e : E} {x y : X}

include H

theorem speed (hx : x ∈ (P.walk e).support) (hy : y ∈ (P.walk e).support) :
    gd R.graph x y ≤ |(R.ruler e).ρ x-(R.ruler e).ρ y| := by
  refine (walk_speed H.connected (P.walk e) (R.ruler e).ρ ?_ ?_).2 x hx y hy
  · intro u hu v hv h
    exact (H.coarse _ _ (H.edge_near h) e (P.supported _ _ hu)
      (P.supported _ _ hv)).trans_eq (gd_adj h)
  rw [(R.ruler e).origin,sub_zero,P.m]

include P in
theorem passage {C : R.Catalogue} {N : C.Junctions}
    (hu : N.onPort e (R.ruler e).left) (hv : N.onPort e (R.ruler e).right) :
    N.Passage e := by
  refine ⟨hu,hv,P.walk e,?_⟩
  intro i hi
  by_cases ht : R.atlas.tag ((P.walk e).getVert i) = R.atlas.tag ((P.walk e).getVert (i+1))
  · exact .inl ht
  obtain ⟨l,hl,_,_⟩ := (H.near _ _ (H.edge_near ((P.walk e).adj_getVert_succ hi))).resolve_left ht
  exact .inr ⟨l,hl,(H.common_name hl ht (P.supported _ _ ((P.walk e).getVert_mem_support i))
    (P.supported _ _ ((P.walk e).getVert_mem_support (i+1)))).symm⟩

end Tracks
end KiwiLean.R412.Routing.Scheme
