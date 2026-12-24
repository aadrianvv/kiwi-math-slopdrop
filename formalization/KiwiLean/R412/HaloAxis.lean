import KiwiLean.R412.HaloMetric

/-!
# R412: the single-coordinate halo witness

If a ball contains a point outside the support then all the
supported points in that ball have a common endpoint projection.
Extend the projection to the halo by any supported point within
its defining radius. Only edges internal to the support can
then have a nonconstant projection.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X : Type*} {G : SimpleGraph X} {D R : ℝ} {a b x y z : X}

/-- A local geometric certificate for a single edge.
The metric itself is not a field: it is determined by the
graph, the support and the radius. -/
structure HaloAxis (G : SimpleGraph X) (D R : ℝ) where
  core : Set X
  left : X
  right : X
  t : X → ℝ
  length : ℝ
  connected : G.Connected
  unit : 0 < D
  range : D ≤ R
  start : left ∈ core
  stop : right ∈ core
  long : 0 < length
  origin : t left = 0
  finish : t right = length
  bounds : ∀ x ∈ core, 0 ≤ t x ∧ t x ≤ length
  reach : ∀ x ∈ core, (halo G core R).Reachable left x
  far : ∀ a ∉ core, D < gd G a left ∧ D < gd G a right
  foreign : ∀ a ∉ core, ∀ x ∈ core, ∀ y ∈ core,
    gd G a x ≤ R+1 → gd G a y ≤ R+1 →
    t x = t y ∧ (t x = 0 ∨ t x = length)
  hit : ∀ x ∈ core, ∀ y ∈ core, G.Adj x y → t x < t y →
    ∀ z ∈ core, t x ≤ t z → t z ≤ t y →
      (z = left ∨ z = right ∨ 0 < t z ∧ t z < length) → gd G x z ≤ D

namespace HaloAxis

variable (A : HaloAxis G D R)

abbrev tube := halo G A.core R

def rep (x : X) :=
  if x ∈ A.core then x else
    if h : inside G A.core R x then h.choose else A.left

def ext (x : X) := A.t (A.rep x)

theorem rep_mem (x : X) : A.rep x ∈ A.core := by
  unfold rep
  split
  · assumption
  split
  · next h => exact h.choose_spec.1
  exact A.start

theorem ext_eq (hx : x ∈ A.core) : A.ext x = A.t x := by
  simp only [ext,rep,ite_eq_left hx]

theorem near (hx : inside G A.core R x) : gd G x (A.rep x) ≤ R := by
  unfold rep
  split
  · rw [gd_self]; exact A.unit.le.trans A.range
  exact hx.choose_spec.2

theorem boundary (h : A.tube.Adj x y) (hx : x ∉ A.core) :
    A.ext x = A.ext y ∧ (A.ext x = 0 ∨ A.ext x = A.length) := by
  apply A.foreign _ hx _ (A.rep_mem _) _ (A.rep_mem _)
  · linarith [A.near h.2.1]
  linarith [A.near h.2.2,gd_tri A.connected x y (A.rep y),gd_adj h.1]

theorem change (h : A.tube.Adj x y) (ht : A.ext x < A.ext y) :
    x ∈ A.core ∧ y ∈ A.core := by
  exact ⟨Classical.byContradiction fun hx => ht.ne (A.boundary h hx).1,
    Classical.byContradiction fun hy => ht.ne (A.boundary h.symm hy).1.symm⟩

@[instance_reducible] def metric :=
  coreMetric G A.core R A.left A.start A.reach

theorem dist_eq (hx : x ∈ A.core) (hy : y ∈ A.core) :
    pdist A.metric x y = gd A.tube x y := by
  change gd A.tube (clampCore A.core A.left x) (clampCore A.core A.left y) = _
  rw [clampCore_eq _ hx,clampCore_eq _ hy]

theorem exact_local (hx : x ∈ A.core) (hy : y ∈ A.core) (h : gd G x y ≤ R) :
    pdist A.metric x y = gd G x y :=
  (A.dist_eq hx hy).trans (halo.local_eq A.connected hx h).2

theorem shortest (hx : x ∈ A.core) (hy : y ∈ A.core) :
    ∃ p : A.tube.Walk x y, (p.length:ℝ) = pdist A.metric x y := by
  obtain ⟨p,hp⟩ := ((A.reach x hx).symm.trans (A.reach y hy)).exists_walk_length_eq_dist
  exact ⟨p,by rw [A.dist_eq hx hy,hp]; rfl⟩

end HaloAxis
end KiwiLean.R412.Routing
