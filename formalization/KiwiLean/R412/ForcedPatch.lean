import KiwiLean.R412.IntervalReadout

/-!
# R412: the coordinate patch forced by the endpoint gap

A short graph walk from a mark cannot change its original
edge name: at each step both endpoint exits are forbidden.
The same coordinate table therefore gives the graph-only
collar sign rule used by the tag scan.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

namespace Readout

variable (R : H.Readout O p F D)

theorem distant_neighbor {r a : ℝ} (h : R.Remote e x a) (hy : gd G x y ≤ r) :
    R.Remote e y (a-r) := by
  intro u hu
  have hh := gd_tri R.connected (R.rep u) y x
  rw [gd_sym G y x] at hh
  linarith [h u hu]

theorem follow (w : G.Walk x y) (hx : R.edge x = e)
    (hw : ∀ v ∈ w.support, R.Remote e v (2*D)) : R.edge y = e := by
  induction w with
  | nil => exact hx
  | cons h w ih =>
    rw [SimpleGraph.Walk.support_cons] at hw
    exact ih (R.step hx (hw _ (List.mem_cons_of_mem _ w.start_mem_support)) h).1
      (fun z hz => hw _ (List.mem_cons_of_mem _ hz))

theorem stay {r a : ℝ} (hx : R.edge x = e) (h : R.Remote e x a)
    (ha : r+2*D ≤ a) (hy : gd G x y ≤ r) : R.edge y = e := by
  obtain ⟨w,hw⟩ := R.connected.exists_walk_length_eq_dist x y
  have hl : (w.length : ℝ) = gd G x y := by rw [hw]; rfl
  apply R.follow w hx
  intro z hz
  have ht : 0 ≤ gd G z y := by unfold gd; positivity
  have hh : gd G x z ≤ r := by linarith [support_dist w hz]
  intro u hu
  linarith [R.distant_neighbor h hh u hu]

def patch {J : ℝ} (hj : 10*D ≤ J) (hx : R.edge x = e) (h : R.Remote e x (1000*J)) :
    Patch G D x := by
  have hw (u : X) (hu : gd G x u ≤ 2000*D) : R.edge u = e :=
    R.stay hx h (by linarith [R.positive]) hu
  refine ⟨R.pos,?_,?_⟩
  · intro u v hu hv he
    have hr : R.Remote e u (2*D) := by
      intro c hc
      linarith [R.distant_neighbor h hu c hc,R.positive]
    exact (R.step (hw _ hv) hr he.symm).2.2
  intro u v hu hv h₁
  exact (R.inverse_pos ((hw _ hu).trans (hw _ hv).symm)).trans
    (mul_le_of_le_one_right R.positive.le h₁)

theorem detect {b z : X} {J : ℝ} (hj : 10*D ≤ J) (hx : R.edge x = e)
    (h : R.Remote e x (1000*J)) (hb : 1000*D ≤ gd G x b)
    (hb' : gd G x b ≤ 1010*D) (hpos : R.pos x < R.pos b)
    (hz : gd G x z ≤ 100*D) (hfar : 10*D < gd G x z) :
    G.dist z b < G.dist x b ↔ R.pos x < R.pos z :=
  (R.patch hj hx h).detect R.connected R.positive hz hfar hb hb' hpos

end Readout
end Diagram
end KiwiLean.R412.Routing
