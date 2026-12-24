import KiwiLean.R412.HaloProjection

/-!
# R412: the observable gap from a distant endpoint

At every genuine interior point, the sum of its two computed
distances exceeds the computed port distance by at most 10 D.
The direct graph distance to either endpoint is therefore at
most the corresponding projected gap plus 5 D.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X : Type*} {G : SimpleGraph X} {D R : ℝ} {a b x y z : X}

namespace HaloAxis

variable (A : HaloAxis G D R)

theorem monotone (hx : x ∈ A.core) (hy : y ∈ A.core) :
    gd G x y ≤ pdist A.metric x y := by
  rw [A.dist_eq hx hy]
  unfold gd
  exact_mod_cast ((A.reach x hx).symm.trans (A.reach y hy)).dist_anti halo.le

theorem length_le : gd G A.left A.right ≤ A.projection.ρ A.right := by
  rw [show A.projection.ρ A.right = pdist A.metric A.left A.right from A.projection.stop]
  exact A.monotone A.start A.stop

theorem gaps (hx : x ∈ A.core) (ht : 0 < A.t x ∧ A.t x < A.length) :
    gd G A.left x ≤ A.projection.ρ x + 5*D ∧
    gd G A.right x ≤ A.projection.ρ A.right - A.projection.ρ x + 5*D := by
  have hh := Coarse.detour A.metric (A.passes A.start A.stop hx (.inr (.inr ht))
    (by rw [A.origin]; exact ht.1.le) (by rw [A.finish]; exact ht.2.le)
    (by rw [A.origin,A.finish]; exact A.long))
  rw [show A.projection.ρ A.right = pdist A.metric A.left A.right from A.projection.stop]
  change gd G A.left x ≤ Coarse.rho A.metric A.left A.right x + 5*D ∧
    gd G A.right x ≤ pdist A.metric A.left A.right -
      Coarse.rho A.metric A.left A.right x + 5*D
  rw [pdist_sym _ x A.right] at hh
  unfold Coarse.rho
  exact ⟨by linarith [A.monotone A.start hx],by linarith [A.monotone A.stop hx]⟩

theorem far_right (hx : x ∈ A.core) (ht : A.t x < A.length)
    (hx' : R < gd G A.right x) (h : R < gd G A.left A.right) :
    R < A.projection.ρ A.right - A.projection.ρ x + 5*D := by
  rcases (A.bounds _ hx).1.eq_or_lt with he|hl
  · have hh := A.projection.endpoint_low x ((A.position hx).trans he.symm)
    linarith [A.length_le]
  exact hx'.trans_le (A.gaps hx ⟨hl,ht⟩).2

theorem far_left (hx : x ∈ A.core) (ht : 0 < A.t x)
    (hx' : R < gd G A.left x) (h : R < gd G A.left A.right) :
    R < A.projection.ρ x + 5*D := by
  rcases (A.bounds _ hx).2.eq_or_lt with he|hr
  · have hh : A.projection.ρ A.right ≤ A.projection.ρ x + 5*D :=
      A.projection.endpoint_high x ((A.position hx).trans he)
    exact h.trans_le (A.length_le.trans hh)
  exact hx'.trans_le (A.gaps hx ⟨ht,hr⟩).1

end HaloAxis
end KiwiLean.R412.Routing
