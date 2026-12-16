import KiwiLean.R412.HaloAxis

/-!
# R412: the passage inequalities by shortest paths in the halo

At a strict crossing only the old core-to-core edges can
change the value, so the passing sample is in the core.
Its exact local distance to the chosen sample then supplies
the inequality for the computed finite pseudometric.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X : Type*} {G : SimpleGraph X} {D R : ℝ} {a b x y z : X}

theorem walk_cross {f : X → ℝ} (p : G.Walk x y) {r : ℝ} (hx : f x ≤ r) (hy : r < f y) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, G.Adj a b ∧ f a ≤ r ∧ r < f b := by
  induction p with
  | nil => exact (hy.not_ge hx).elim
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.support_cons]
    rcases lt_or_ge r (f b) with h|h
    · exact ⟨a,by simp,b,List.mem_cons_of_mem _ q.start_mem_support,hab,hx,h⟩
    obtain ⟨u,hu,v,hv,hh⟩ := ih h hy
    exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,hh⟩

theorem walk_cross' {f : X → ℝ} (p : G.Walk x y) {r : ℝ} (hx : f x < r) (hy : r ≤ f y) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, G.Adj a b ∧ f a < r ∧ r ≤ f b := by
  induction p with
  | nil => exact (hx.not_ge hy).elim
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.support_cons]
    rcases lt_or_ge (f b) r with h|h
    · obtain ⟨u,hu,v,hv,hh⟩ := ih h hy
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,hh⟩
    exact ⟨a,by simp,b,List.mem_cons_of_mem _ q.start_mem_support,hab,hx,h⟩

namespace HaloAxis

variable (A : HaloAxis G D R)

def central (z : X) := z = A.left ∨ z = A.right ∨ 0 < A.t z ∧ A.t z < A.length

theorem passage (p : A.tube.Walk x y) (hz : z ∈ A.core) (hc : A.central z)
    (hx : A.ext x ≤ A.t z) (hy : A.t z ≤ A.ext y) (hne : A.ext x < A.ext y) :
    ∃ a ∈ p.support, a ∈ A.core ∧ gd G a z ≤ D := by
  have hh : ∃ a ∈ p.support, ∃ b, A.tube.Adj a b ∧
      A.ext a ≤ A.t z ∧ A.t z ≤ A.ext b ∧ A.ext a < A.ext b := by
    rcases hy.eq_or_lt with he|hl
    · obtain ⟨a,ha,b,_,hab,hl,hr⟩ := walk_cross' p (hne.trans_eq he.symm) hy
      exact ⟨a,ha,b,hab,hl.le,hr,hl.trans_le hr⟩
    obtain ⟨a,ha,b,_,hab,hl,hr⟩ := walk_cross p hx hl
    exact ⟨a,ha,b,hab,hl,hr.le,hl.trans_lt hr⟩
  obtain ⟨a,ha,b,hab,hl,hr,he⟩ := hh
  obtain ⟨h₁,h₂⟩ := A.change hab he
  rw [A.ext_eq h₁] at hl he
  rw [A.ext_eq h₂] at hr he
  exact ⟨a,ha,h₁,A.hit _ h₁ _ h₂ hab.1 he _ hz hl hr hc⟩

theorem passes (hx : x ∈ A.core) (hy : y ∈ A.core) (hz : z ∈ A.core) (hc : A.central z)
    (hl : A.t x ≤ A.t z) (hr : A.t z ≤ A.t y) (hne : A.t x < A.t y) :
    Coarse.passes A.metric D x y z := by
  obtain ⟨p,hp⟩ := A.shortest hx hy
  obtain ⟨a,ha,h₁,h₂⟩ := A.passage p hz hc (by rwa [A.ext_eq hx])
    (by rwa [A.ext_eq hy]) (by rwa [A.ext_eq hx,A.ext_eq hy])
  refine ⟨a,?_,?_⟩
  · rw [A.dist_eq hx h₁,A.dist_eq h₁ hy]
    exact (support_dist p ha).trans_eq hp
  rw [A.exact_local h₁ hz (h₂.trans A.range)]
  linarith [A.unit]

theorem reverse_passes {d : PseudoMetricSpace X} (h : Coarse.passes d D x y z) :
    Coarse.passes d D y x z := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,by rwa [pdist_sym d y a,pdist_sym d a x,pdist_sym d y x,add_comm],hb⟩

end HaloAxis
end KiwiLean.R412.Routing
