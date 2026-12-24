import KiwiLean.R412.SectorRails
import KiwiLean.R412.SectorPlan
import KiwiLean.R412.ForestGeometry

/-!
# R412: the scheme read from a calibrated terrain

Use the center and halo distances of each named physical edge,
the sampled graph sites, the pin tests, and the two directed
links of every long edge. The hidden lengths and interpolation
are not read by these ruler or matrix definitions.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {I : Type} {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

def paired (e : E) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ x ∈ T.core e ∧ y ∈ T.core e
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def support [Fintype X] (e : E) := univ.filter (· ∈ T.core e)

omit [Fintype E] in
theorem support_iff [Fintype X] : x ∈ T.support e ↔ x ∈ T.core e :=
  mem_filter.trans (and_iff_right (mem_univ x))

structure Plot (I : Type) where
  ready : T.Grounded
  rail : T.Rails
  trees : I → SimpleGraph X
  Δ : ℕ
  b : ℕ
  W : ℕ
  delta : 1 ≤ Δ
  reach : 2000*(Δ:ℝ)*d ≤ R
  cap : StarPlan.allowance (Fintype.card E) (Fintype.card (Rays S)) ≤ b

namespace Plot

variable {T} (P : T.Plot I)

def ruler (e : E) : Ruler X (P.rail.steps e) d :=
  (P.rail.sites e).ruler (T.paired e) (T.tied e)
    (show (1:ℝ) ≤ 1000000*P.Δ by have := P.delta; norm_cast; omega)

abbrev Pins := Σ e, Fin (P.rail.steps e + 1)

def scheme [Fintype X] : Scheme X P.Pins I C (Rays S) E where
  graph := G
  atlas := T.atlas
  plan := P.ready.plan
  anchor j := (P.rail.sites j.1).atSite j.2
  trees := P.trees
  b := P.b
  Δ := P.Δ
  D := d
  W := P.W
  steps := P.rail.steps
  ruler := P.ruler
  support := T.support
  aux := T.auxiliary

variable [Fintype X]

theorem large : 13*(P.scheme.radius:ℝ) ≤ R := by
  rw [P.scheme.radius_eq]
  change 13*(100*P.Δ*(d:ℝ)) ≤ R
  nlinarith [P.reach,Nat.cast_nonneg (α := ℝ) P.Δ,Nat.cast_nonneg (α := ℝ) d]

theorem near {a : ℝ} (h : a ≤ 2*(P.scheme.radius:ℝ)) : a ≤ R :=
  h.trans (by linarith [P.large,Nat.cast_nonneg (α := ℝ) P.scheme.radius])

theorem is_end (h : H.meets e u) : (P.scheme.ruler e).endpoint (T.port u) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem pin (e : E) (h : T.auxiliary x) : (P.scheme.ruler e).endpoint (T.project e x) := by
  obtain ⟨u,hu,hh⟩ := P.ready.projected_end e h
  rw [hh]
  exact P.is_end hu

theorem gate_pin (e : E) (l : Rays S) :
    (P.scheme.ruler e).endpoint (P.scheme.plan.project e (T.atlas.gate l)) :=
  P.pin _ (T.auxiliary_port _)

theorem site_covered (e : E) (j : Fin (P.rail.steps e+1)) :
    P.scheme.anchor ⟨e,j⟩ ∈ P.scheme.support e :=
  T.support_iff.mpr (P.rail.supported (P.rail.site_mem e j))

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
