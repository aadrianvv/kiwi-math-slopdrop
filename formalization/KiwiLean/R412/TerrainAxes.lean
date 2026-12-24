import KiwiLean.R412.TerrainHalf
import KiwiLean.R412.TerrainCollar
import KiwiLean.R412.HaloTracks

/-!
# R412: the actual halo calculations on a tagged physical graph

The inverse inequality and the mixed-collar geometry supply
the entire finite halo witness. On every supported graph edge
the geometric coordinate changes by at most one. Every
increasing subinterval is part of the actual embedding arc.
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

variable [Fintype E]

theorem hit (hx : x ∈ T.core e) (hy : y ∈ T.core e)
    (hxy : G.Adj x y) (ht : T.axis e x < T.axis e y)
    (hz : z ∈ T.core e) (hl : T.axis e x ≤ T.axis e z) (hr : T.axis e z ≤ T.axis e y)
    (hc : z = T.port (H.src e) ∨ z = T.port (H.dst e) ∨
      0 < T.axis e z ∧ T.axis e z < O.length e) : gd G x z ≤ D := by
  have he : O.atPos e (T.axis e z) = F.send z := by
    rcases hc with rfl|rfl|hc
    · rw [T.own (T.start e) ⟨le_rfl,(T.intrinsic.positive e).le⟩,T.start]
    · rw [T.own (T.finish e) ⟨(T.intrinsic.positive e).le,le_rfl⟩,T.finish]
    exact T.interior hz hc
  have hh := (T.crossing hx hy hxy ht).2 _ ⟨hl,hr⟩
  rw [he] at hh
  obtain ⟨s,hs,hs'⟩ := hh
  apply T.inverse
  rw [← hs',← F.start x y]
  refine (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) _ _).trans ?_
  rw [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs.1]
  linarith [hs.2]

def haloAxis (e : E) : HaloAxis G D R where
  core := T.core e
  left := T.port (H.src e)
  right := T.port (H.dst e)
  t := T.axis e
  length := O.length e
  connected := T.connected
  unit := by linarith [T.unit]
  range := by linarith [T.unit,T.radius]
  start := T.left e
  stop := T.right e
  long := T.intrinsic.positive e
  origin := T.own (T.start e) ⟨le_rfl,(T.intrinsic.positive e).le⟩
  finish := T.own (T.finish e) ⟨(T.intrinsic.positive e).le,le_rfl⟩
  bounds _ h := T.extent h
  reach _ h := T.reaches h
  far _ h := T.port_far h
  foreign _ h _ hx _ hy := T.foreign h hx hy
  hit _ hx _ hy h t _ hz := T.hit hx hy h t hz

def line (e : E) := (T.haloAxis e).projection

theorem coordinate (hx : x ∈ T.core e) : (T.line e).t x = T.axis e x :=
  (T.haloAxis e).position hx

theorem short_span (hx : x ∈ T.core e) (hy : y ∈ T.core e) (h : gd G x y ≤ R) :
    |(T.line e).ρ x-(T.line e).ρ y| ≤ gd G x y :=
  (T.haloAxis e).local_bound hx hy h

theorem true_step (hx : x ∈ T.core e) (hy : y ∈ T.core e) (hxy : G.Adj x y) :
    |(T.line e).t x-(T.line e).t y| ≤ 1 ∧
    ∀ q ∈ Set.Ioc ((T.line e).t x) ((T.line e).t y), O.atPos e q ∈ F.arc x y := by
  rw [T.coordinate hx,T.coordinate hy]
  refine ⟨T.varies hx hy hxy,?_⟩
  intro q hq
  exact (T.crossing hx hy hxy (hq.1.trans_le hq.2)).2 q ⟨hq.1.le,hq.2⟩

theorem track (e : E) :
    ∃ p : G.Walk (T.port (H.src e)) (T.port (H.dst e)),
      (p.length:ℝ) = (T.line e).ρ (T.port (H.dst e)) ∧
      (∀ x ∈ p.support, x ∈ T.core e) ∧
      ∀ x t, t ∈ Set.Icc 0 (O.length e) → F.send x = O.atPos e t →
        ∃ z ∈ p.support, gd G x z ≤ D := by
  obtain ⟨p,hp,hs,hc⟩ := (T.haloAxis e).track
  refine ⟨p,hp,hs,?_⟩
  intro x t ht hx
  rcases ht.1.eq_or_lt with rfl|h₁
  · exact ⟨T.port (H.src e),p.start_mem_support,T.inverse x (T.port (H.src e)) (by rw [hx,T.start,dist_self]; norm_num)⟩
  rcases ht.2.eq_or_lt with rfl|h₂
  · exact ⟨T.port (H.dst e),p.end_mem_support,T.inverse x (T.port (H.dst e)) (by rw [hx,T.finish,dist_self]; norm_num)⟩
  refine hc x (T.written _ ht hx) (.inr (.inr ?_))
  change 0 < T.axis e x ∧ T.axis e x < O.length e
  rw [T.own hx ht]
  exact ⟨h₁,h₂⟩

end Terrain
end Diagram
end KiwiLean.R412.Routing
