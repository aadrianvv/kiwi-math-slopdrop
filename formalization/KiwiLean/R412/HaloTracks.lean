import KiwiLean.R412.HaloProjection

/-!
# R412: the computed geodesic never leaves its core

After any zero value, a walk to the far port must return
within D of the starting port at its next strict increase.
On a shortest walk this places the whole prefix in that ball.
The dual argument works at the full value. Thus no halo point
can lie on a shortest port-to-port path: such a point has an
endpoint value and is far from both ports.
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

theorem low_prefix (p : A.tube.Walk A.left A.right)
    (hp : (p.length:ℝ) = pdist A.metric A.left A.right)
    (hx : x ∈ p.support) (ht : A.ext x = 0) : gd G x A.left ≤ D := by
  let q := p.takeUntil x hx
  let w := p.dropUntil x hx
  have he : (q.length:ℝ)+w.length = p.length := by
    rw [← Nat.cast_add,← SimpleGraph.Walk.length_append,p.take_spec hx]
  have hr : A.ext A.right = A.length := (A.ext_eq A.stop).trans A.finish
  obtain ⟨a,ha,hm,hd⟩ := A.passage w A.start (.inl rfl)
    (by rw [ht,A.origin]) (by rw [hr,A.origin]; exact A.long.le) (by rw [ht,hr]; exact A.long)
  have hc := pdist_tri A.metric A.left a A.right
  rw [pdist_sym _ A.left a,A.exact_local hm A.start (hd.trans A.range),A.dist_eq hm A.stop] at hc
  have hl : gd G A.left x ≤ q.length := by
    unfold gd
    exact_mod_cast SimpleGraph.dist_le (q.mapLe halo.le) |>.trans_eq (q.length_mapLe halo.le)
  rw [gd_sym]
  have hn : 0 ≤ gd A.tube x a := by unfold gd; positivity
  linarith [support_dist w ha]

theorem high_suffix (p : A.tube.Walk A.left A.right)
    (hp : (p.length:ℝ) = pdist A.metric A.left A.right)
    (hx : x ∈ p.support) (ht : A.ext x = A.length) : gd G x A.right ≤ D := by
  let q := p.takeUntil x hx
  let w := p.dropUntil x hx
  have he : (q.length:ℝ)+w.length = p.length := by
    rw [← Nat.cast_add,← SimpleGraph.Walk.length_append,p.take_spec hx]
  have hl : A.ext A.left = 0 := (A.ext_eq A.start).trans A.origin
  obtain ⟨a,ha,hm,hd⟩ := A.passage q A.stop (.inr (.inl rfl))
    (by rw [hl,A.finish]; exact A.long.le) (by rw [A.finish,ht]) (by rw [hl,ht]; exact A.long)
  have hc := pdist_tri A.metric A.left a A.right
  rw [A.exact_local hm A.stop (hd.trans A.range),A.dist_eq A.start hm] at hc
  have hr : gd G x A.right ≤ w.length := by
    unfold gd
    exact_mod_cast SimpleGraph.dist_le (w.mapLe halo.le) |>.trans_eq (w.length_mapLe halo.le)
  have hn : 0 ≤ gd A.tube a x := by unfold gd; positivity
  linarith [support_dist q ha]

theorem supported (p : A.tube.Walk A.left A.right)
    (hp : (p.length:ℝ) = pdist A.metric A.left A.right)
    (hx : x ∈ p.support) : x ∈ A.core := by
  by_contra hn
  have hh : A.ext x = 0 ∨ A.ext x = A.length := by
    by_cases h : inside G A.core R x
    · have hu : gd G x (A.rep x) ≤ R + 1 := by linarith [A.near h]
      exact (A.foreign x hn _ (A.rep_mem _) _ (A.rep_mem _) hu hu).2
    exact .inl (by rw [ext,rep,ite_eq_right hn,dite_eq_right h,A.origin])
  rcases hh with h|h
  · exact (A.far _ hn).1.not_ge (A.low_prefix p hp hx h)
  exact (A.far _ hn).2.not_ge (A.high_suffix p hp hx h)

theorem track :
    ∃ p : G.Walk A.left A.right, (p.length:ℝ) = A.projection.ρ A.right ∧
      (∀ x ∈ p.support, x ∈ A.core) ∧
      ∀ x ∈ A.core, A.central x → ∃ z ∈ p.support, gd G x z ≤ D := by
  obtain ⟨p,hp⟩ := A.shortest A.start A.stop
  refine ⟨p.mapLe halo.le,?_,?_⟩
  · rw [p.length_mapLe]
    exact hp.trans A.projection.stop.symm
  rw [p.support_mapLe_eq_support]
  refine ⟨fun _ h => A.supported p hp h,?_⟩
  intro x hx hc
  have hl : A.ext A.left = 0 := (A.ext_eq A.start).trans A.origin
  have hr : A.ext A.right = A.length := (A.ext_eq A.stop).trans A.finish
  obtain ⟨a,ha,_,hd⟩ := A.passage p hx hc
    (by rw [hl]; exact (A.bounds _ hx).1) (by rw [hr]; exact (A.bounds _ hx).2)
    (by rw [hl,hr]; exact A.long)
  exact ⟨a,ha,by rwa [gd_sym]⟩

end HaloAxis
end KiwiLean.R412.Routing
