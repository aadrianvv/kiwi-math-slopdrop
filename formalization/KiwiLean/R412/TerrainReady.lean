import KiwiLean.R412.TerrainGap

/-!
# R412: the calibrated finite supports

The cluster estimate controls the length of every short ruler.
Each physical point is covered by one of the computed tracks.
At a mixed-tag pair, the shared long edge has a large coarse gap
at both ends, including the end of the observed point's tag.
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

structure Ready : Prop where
  far : 10010*D ≤ R
  close : ∀ u v, T.sectors.tag u = T.sectors.tag v → gd G (T.port u) (T.port v) ≤ D

variable [Fintype E]

omit [Fintype E] in
theorem covers (x : X) :
    ∃ e, x ∈ T.core e ∧ ∃ t ∈ Set.Icc 0 (O.length e), F.send x = O.atPos e t := by
  obtain ⟨e,t,ht,hx⟩ := O.cover (F.send x)
  exact ⟨e,T.written _ ht hx,t,ht,hx⟩

theorem length_long (he : e ∉ S) : R < (T.line e).ρ (T.port (H.dst e)) :=
  (T.separates he).trans_le (T.haloAxis e).length_le

theorem near_tags (h : gd G x y ≤ R+1) (hne : T.tag x ≠ T.tag y) :
    ∃ f ∉ S, T.sectors.atNode (T.tag x) f ∧ T.sectors.atNode (T.tag y) f ∧
      ∀ a, gd G x a ≤ R+1 → (∀ u, R+1 < gd G a (T.port u)) ∧
        T.axis f a ∈ Set.Ioo 0 (O.length f) := by
  rcases T.mixed x with hm|⟨f,hf,hm⟩
  · exact (hne (hm _ h).symm).elim
  obtain ⟨s,hs,hh⟩ := (hm x (by rw [gd_self]; linarith [T.unit,T.radius])).1
  obtain ⟨t,ht,hu⟩ := (hm y h).1
  refine ⟨f,hf,T.position _ _ _ (Set.Ioo_subset_Icc_self hs) hh,
    T.position _ _ _ (Set.Ioo_subset_Icc_self ht) hu,?_⟩
  intro a ha
  obtain ⟨⟨b,hb,hb'⟩,hp⟩ := hm a ha
  exact ⟨hp,by rwa [T.own hb' (Set.Ioo_subset_Icc_self hb)]⟩

namespace Ready

variable {T} (P : T.Ready)
include P

theorem short (he : e ∈ S) : (T.line e).ρ (T.port (H.dst e)) ≤ D := by
  have hh := P.close _ _ (T.sectors.short he)
  exact ((T.line e).stop.trans ((T.haloAxis e).exact_local (T.left e) (T.right e)
    (hh.trans (by linarith [T.radius,T.unit])))).le.trans hh

theorem deep (hx : x ∈ T.core e) (ht : T.axis e x ∈ Set.Ioo 0 (O.length e))
    (hf : ∀ u, R+1 < gd G x (T.port u)) :
    10000*D ≤ (T.line e).ρ x ∧ 10000*D ≤ (T.line e).ρ (T.port (H.dst e)) - (T.line e).ρ x := by
  have hl := hf (H.src e)
  have hr := hf (H.dst e)
  rw [gd_sym] at hl hr
  have hh : gd G (T.port (H.src e)) x ≤ (T.line e).ρ x + 5*D ∧
      gd G (T.port (H.dst e)) x ≤ (T.line e).ρ (T.port (H.dst e)) - (T.line e).ρ x + 5*D :=
    (T.haloAxis e).gaps hx ht
  exact ⟨by linarith [T.unit,P.far,hh.1],by linarith [T.unit,P.far,hh.2]⟩

end Ready

end Terrain
end Diagram
end KiwiLean.R412.Routing
