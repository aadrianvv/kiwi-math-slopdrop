import KiwiLean.R412.TerrainReady
import KiwiLean.R412.WalkSampling

/-!
# R412: arbitrary shortest halo walks give calibrated rulers

The visible path is determined by its endpoints and by ordinary
breadth-first search in the finite halo. Ties among shortest
walks need not be broken using hidden positions. Subsample
every 32D units; keep the two endpoints in all cases.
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

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

structure Rails where
  route : ∀ e, (T.haloAxis e).tube.Walk (T.port (H.src e)) (T.port (H.dst e))
  shortest : ∀ e, ((route e).length:ℝ) = (T.line e).ρ (T.port (H.dst e))

def rails : T.Rails where
  route e := ((T.haloAxis e).shortest (T.left e) (T.right e)).choose
  shortest e := ((T.haloAxis e).shortest (T.left e) (T.right e)).choose_spec.trans
    (T.line e).stop.symm

namespace Rails

variable {T} (N : T.Rails)

def walk (e : E) : G.Walk (T.port (H.src e)) (T.port (H.dst e)) :=
  (N.route e).mapLe halo.le

theorem measured (e : E) : ((N.walk e).length:ℝ) = (T.line e).ρ (T.port (H.dst e)) := by
  rw [walk,SimpleGraph.Walk.length_mapLe,N.shortest]

theorem supported (hx : x ∈ (N.walk e).support) : x ∈ T.core e := by
  rw [walk,SimpleGraph.Walk.support_mapLe_eq_support] at hx
  exact (T.haloAxis e).supported (N.route e) ((N.shortest e).trans (T.line e).stop) hx

theorem speed (e : E) (i : ℕ) (hi : i < (N.walk e).length) :
    |(T.line e).ρ ((N.walk e).getVert (i+1)) - (T.line e).ρ ((N.walk e).getVert i)| ≤ 1 := by
  have hh := gd_adj ((N.walk e).adj_getVert_succ hi).symm
  exact (T.short_span (N.supported ((N.walk e).getVert_mem_support _))
    (N.supported ((N.walk e).getVert_mem_support _))
    (hh.le.trans (by linarith [T.unit,T.radius]))).trans_eq hh

def steps (e : E) := ProjectionAxis.intervals d (N.walk e).length

def sites (e : E) : (T.line e).Sites (N.steps e) :=
  (T.line e).sitesOfWalk (N.walk e) (N.measured e) (N.speed e)

theorem site_mem (e : E) (i : Fin (N.steps e+1)) :
    (N.sites e).atSite i ∈ (N.walk e).support :=
  (T.line e).sitesOfWalk_mem (N.walk e) (N.measured e) (N.speed e) i

theorem covers (ht : t ∈ Set.Icc 0 (O.length e)) (hx : F.send x = O.atPos e t) :
    ∃ z ∈ (N.walk e).support, gd G x z ≤ d := by
  rcases ht.1.eq_or_lt with rfl|h₁
  · exact ⟨_,(N.walk e).start_mem_support,T.inverse _ _ (by rw [hx,T.start,dist_self]; norm_num)⟩
  rcases ht.2.eq_or_lt with rfl|h₂
  · exact ⟨_,(N.walk e).end_mem_support,T.inverse _ _ (by rw [hx,T.finish,dist_self]; norm_num)⟩
  have hc : (T.haloAxis e).central x := by
    refine .inr (.inr ?_)
    change 0 < T.axis e x ∧ T.axis e x < O.length e
    rw [T.own hx ht]
    exact ⟨h₁,h₂⟩
  let A := T.haloAxis e
  have hl : A.ext A.left = 0 := (A.ext_eq A.start).trans A.origin
  have hr : A.ext A.right = A.length := (A.ext_eq A.stop).trans A.finish
  have hm := A.bounds x (T.written _ ht hx)
  obtain ⟨a,ha,_,hd⟩ := A.passage (N.route e) (T.written _ ht hx) hc
    (hl.le.trans hm.1) (hm.2.trans hr.ge) (hl.trans_lt (A.long.trans_eq hr.symm))
  rw [walk,SimpleGraph.Walk.support_mapLe_eq_support]
  exact ⟨a,ha,by rwa [gd_sym]⟩

end Rails

end Terrain
end Diagram
end KiwiLean.R412.Routing
