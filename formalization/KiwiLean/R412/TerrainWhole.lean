import KiwiLean.R412.TerrainMesh

/-!
# R412: support connectivity along full edges

The two ends of a supported physical edge are in the same
halo component, including when the edge crosses a seam. The
same is true throughout an incident short component by the
cut definition of graph connectivity.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

def tube (e : E) := halo G (T.core e) R

theorem reach_whole (h : ∀ y ∈ T.core f, y ∈ T.core e)
    (ht : t ∈ Set.Icc 0 (O.length f)) (hx : F.send x = O.atPos f t) :
    (T.tube e).Reachable (T.port (H.src f)) x := by
  have hh (r : ℝ) (hr : r ∈ Set.Icc 0 (O.length f)) :
      ∃ y, dist (F.send y) (O.atPos f r) ≤ 2 ∧
        (y ∈ T.core e ∨ gd G y (T.mark f) ≤ D) := by
    obtain ⟨y,s,hs,hy,hs'⟩ := T.sample _ hr
    exact ⟨y,by rw [hy]; exact (segment _ _ _ _).trans hs',.inl (h _ (T.written _ hs hy))⟩
  have hp : 0 < D := by linarith [T.unit]
  have hv := h x (T.written _ ht hx)
  have hc := halo.mesh F _ (O.lip f) T.connected hp T.radius T.inverse
    (h _ (T.left f)) (T.start f) hh ht
    (show dist (F.send x) (O.atPos f t) ≤ 2 by rw [hx,dist_self]; norm_num) (.inl hv)
  exact halo.catches.end_close T.connected hp T.radius hc hv (.inl rfl)

theorem port_path (e : E) : (T.tube e).Reachable (T.port (H.src e)) (T.port (H.dst e)) :=
  T.reach_whole (fun _ h => h) ⟨(T.intrinsic.positive e).le,le_rfl⟩ (T.finish e)

theorem short_all (hf : f ∈ S) (hu : T.sectors.atNode (T.sectors.tag (H.src f)) e)
    (hy : y ∈ T.core f) : y ∈ T.core e := by
  have hm := (T.sectors.short_ends hy hf).1
  change T.sectors.atNode (T.tag y) e
  rwa [← hm]

theorem port_link (hu : T.sectors.atNode (T.sectors.tag u) e) (hv : T.sectors.tag u = T.sectors.tag v) :
    (T.tube e).Reachable (T.port u) (T.port v) := by
  have hh := (T.sectors.fibre u v).mp hv
  let Q (w : V) := T.sectors.tag u = T.sectors.tag w ∧
    (T.tube e).Reachable (T.port u) (T.port w)
  have hQ : H.Stable S Q := by
    intro f hf
    have hc := T.sectors.short hf
    have hr (hs : T.sectors.tag u = T.sectors.tag (H.src f)) :
        (T.tube e).Reachable (T.port (H.src f)) (T.port (H.dst f)) :=
      T.reach_whole (fun _ h => T.short_all hf (hs ▸ hu) h)
        ⟨(T.intrinsic.positive f).le,le_rfl⟩ (T.finish f)
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁.trans hc,h₂.trans (hr h₁)⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨h₁.trans hc.symm,h₂.trans (hr (h₁.trans hc.symm)).symm⟩
  exact ((hh Q hQ).mp ⟨rfl,.rfl⟩).2

theorem from_port (hv : T.sectors.atNode (T.sectors.tag v) e) :
    (T.tube e).Reachable (T.port (H.src e)) (T.port v) := by
  rcases hv with h|h
  · exact T.port_link (.inl rfl) h
  exact (T.port_path e).trans (T.port_link (.inr rfl) h)

end Terrain
end Diagram
end KiwiLean.R412.Routing
