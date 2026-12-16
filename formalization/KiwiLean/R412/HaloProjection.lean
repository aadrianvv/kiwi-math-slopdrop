import KiwiLean.R412.HaloPassage

/-!
# R412: actual coarse coordinates from the finite halo

A supported vertex uses exactly the two BFS distances from
the ports. No choice in the extension affects those values.
The only arbitrary data off the support are clamped to the
left endpoint, so they cannot affect any supported observation.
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

def pin (x : X) := clampCore A.core A.left x

theorem pin_mem (x : X) : A.pin x ∈ A.core := clampCore_mem A.start _

theorem pin_eq (hx : x ∈ A.core) : A.pin x = x := clampCore_eq _ hx

theorem fold (x y : X) : pdist A.metric (A.pin x) y = pdist A.metric x y := by
  change gd A.tube (A.pin (A.pin x)) (A.pin y) = gd A.tube (A.pin x) (A.pin y)
  rw [A.pin_eq (A.pin_mem x)]

theorem unpin (x y z : X)
    (h : Coarse.passes A.metric D (A.pin x) (A.pin y) (A.pin z)) :
    Coarse.passes A.metric D x y z := by
  obtain ⟨a,ha,hb⟩ := h
  have hh (u v : X) : pdist A.metric u (A.pin v) = pdist A.metric u v := by
    rw [pdist_sym _ u,A.fold,pdist_sym]
  rw [A.fold,hh,A.fold,hh] at ha
  rw [hh] at hb
  exact ⟨a,ha,hb⟩

def projection : ProjectionAxis X D where
  d := A.metric
  left := A.left
  right := A.right
  t x := A.t (A.pin x)
  length := A.length
  hd := A.unit
  origin := by rw [A.pin_eq A.start,A.origin]
  finish := by rw [A.pin_eq A.stop,A.finish]
  bounds x := A.bounds _ (A.pin_mem x)
  lo x hx := by
    apply A.unpin
    rw [A.pin_eq A.start,A.pin_eq A.stop]
    apply A.passes (A.pin_mem x) A.stop A.start (.inl rfl)
    · rw [hx,A.origin]
    · rw [A.origin,A.finish]; exact A.long.le
    rw [hx,A.finish]; exact A.long
  hi x hx := by
    apply A.unpin
    rw [A.pin_eq A.start,A.pin_eq A.stop]
    apply reverse_passes
    apply A.passes A.start (A.pin_mem x) A.stop (.inr (.inl rfl))
    · rw [A.origin,A.finish]; exact A.long.le
    · rw [hx,A.finish]
    rw [hx,A.origin]; exact A.long
  cross x y hy ht hx := by
    have hc : A.central (A.pin y) := .inr (.inr ⟨hy,ht.trans hx⟩)
    have hc' : A.central (A.pin x) := .inr (.inr ⟨hy.trans ht,hx⟩)
    constructor
    · apply A.unpin
      rw [A.pin_eq A.start]
      exact A.passes A.start (A.pin_mem x) (A.pin_mem y) hc
        (by rw [A.origin]; exact hy.le) ht.le (by rw [A.origin]; exact hy.trans ht)
    apply A.unpin
    rw [A.pin_eq A.stop]
    apply reverse_passes
    exact A.passes (A.pin_mem y) A.stop (A.pin_mem x) hc' ht.le
      (by rw [A.finish]; exact hx.le) (by rw [A.finish]; exact ht.trans hx)

theorem position (hx : x ∈ A.core) : A.projection.t x = A.t x :=
  congrArg A.t (A.pin_eq hx)

theorem distance (hx : x ∈ A.core) :
    A.projection.ρ x = (gd A.tube A.left x + gd A.tube A.left A.right - gd A.tube A.right x)/2 := by
  change Coarse.rho A.metric A.left A.right x = _
  rw [Coarse.rho,A.dist_eq A.start hx,A.dist_eq A.start A.stop,A.dist_eq A.stop hx]

theorem local_bound (hx : x ∈ A.core) (hy : y ∈ A.core) (h : gd G x y ≤ R) :
    |A.projection.ρ x-A.projection.ρ y| ≤ gd G x y :=
  (Coarse.rho_lipschitz A.metric A.left A.right x y).trans_eq (A.exact_local hx hy h)

end HaloAxis
end KiwiLean.R412.Routing
