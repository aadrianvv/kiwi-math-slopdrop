import KiwiLean.R398.CardyUniform

/-!
# Literal crossing probabilities in a fresh finite lattice domain

The two sets specify the inner tiles incident to the two marked boundary
arcs; for a vertex convention they are collected from boundary edges.
Crossings are walks through open sites in the current domain. Cylinder
independence is established by resampling the unrevealed sites.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure Quad where
  sites : Set Site
  domain : Domain sites
  source : Set Site
  target : Set Site
  offsets : Triple

def Quad.event (Q : Quad) : Set Config :=
  {ω | ∃ x ∈ Q.source, ∃ y ∈ Q.target, Walk (openSites ω ∩ Q.sites) x y}

def Quad.prob (Q : Quad) := (siteLaw critical).real Q.event

def Fresh (E : Set Config) (U : Set Site) : Prop :=
  ∀ ω ν : Config, (∀ x ∉ U, ω x = ν x) → (ω ∈ E ↔ ν ∈ E)

theorem Quad.local_event (Q : Quad) (ω ν : Config) (he : ∀ x ∈ Q.sites, ω x = ν x) :
    ω ∈ Q.event ↔ ν ∈ Q.event := by
  have eq : openSites ω ∩ Q.sites = openSites ν ∩ Q.sites := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  simp only [event,mem_ofPred,eq]

theorem Quad.measurable_event (Q : Quad) : MeasurableSet Q.event := by
  classical
  let f := fun ω => decide (ω ∈ Q.event)
  have m : Measurable f := by
    apply finite_local_measurable Q.domain.1
    intro ω ν he
    simp only [f,Q.local_event ω ν he]
  have pull : Q.event = f ⁻¹' {true} := by ext ω;simp [f]
  rw [pull]
  exact (measurableSet_singleton true).preimage m

theorem Quad.fresh_prob (Q : Quad) {E : Set Config} (me : MeasurableSet E)
    (fresh : Fresh E Q.sites) :
    (siteLaw critical).real (E ∩ Q.event) = (siteLaw critical).real E * Q.prob := by
  have mp := refresh_preserves Q.sites
  have pull : (fun p : Config × Config => refresh Q.sites p.1 p.2) ⁻¹' (E ∩ Q.event) =
      E ×ˢ Q.event := by
    ext p
    have l := fresh (refresh Q.sites p.1 p.2) p.1
      (fun x hx => refresh_out hx p.1 p.2)
    have r := Q.local_event (refresh Q.sites p.1 p.2) p.2
      (fun x hx => refresh_in hx p.1 p.2)
    exact and_congr l r
  rw [← mp.measureReal_preimage (me.inter Q.measurable_event).nullMeasurableSet,pull,
      measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

def hit (Q : Quad) : Config → ℝ := Q.event.indicator (fun _ => 1)

theorem Quad.integrable_hit (Q : Quad) :
    Integrable (hit Q) (siteLaw critical) :=
  (integrable_const _).indicator Q.measurable_event

theorem Quad.hit_fresh (Q : Quad) {E : Set Config} (me : MeasurableSet E)
    (fresh : Fresh E Q.sites) :
    (∫ ω in E, hit Q ω ∂siteLaw critical) = (siteLaw critical).real E * Q.prob := by
  rw [hit,integral_indicator Q.measurable_event,Measure.restrict_restrict Q.measurable_event,
    inter_comm,setIntegral_const,smul_eq_mul,mul_one]
  exact Q.fresh_prob me fresh

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
