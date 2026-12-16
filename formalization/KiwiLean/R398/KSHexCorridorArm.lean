import KiwiLean.R398.KSHexLaneExit
import KiwiLean.R398.KSHexCorridor

/-! # The finite interface-hit bound under a literal corridor
A route connecting the two marked vertices outside the good patch
gives a reference wire with zero offset on the patch. From a hit of
the interface we follow a white lane to the first exit and compare
its exact critical probability to the actual site-arm event. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def LaneArm (V : Set Site) (near far : Site → Prop) : Set Config :=
  {ω | ∃ x y, near x ∧ far y ∧ Walk (openSites ω ∩ V) x y}

theorem laneArm_measurable (V : Set Site) (near far : Site → Prop) :
    MeasurableSet (LaneArm V near far) := by
  let I := {p : Site×Site | near p.1 ∧ far p.2}
  have eq : LaneArm V near far = ⋃ p : I, {ω | Walk (openSites ω ∩ V) p.val.1 p.val.2} := by
    ext ω
    simp only [LaneArm,Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun ⟨x,y,hx,hy,w⟩ => ⟨⟨(x,y),hx,hy⟩,w⟩,
      fun ⟨p,w⟩ => ⟨p.val.1,p.val.2,p.property.1,p.property.2,w⟩⟩
  rw [eq]
  refine MeasurableSet.iUnion fun p => measurableSet_walk (U := fun ω => openSites ω ∩ V) ?_ p.val.1 p.val.2
  intro x
  by_cases hx : x∈V
  · have mp : Measurable (fun ω : Config => ω x) := measurable_pi_apply x
    have eq : {ω : Config | x ∈ openSites ω ∩ V} = (fun ω : Config => ω x) ⁻¹' {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,hx,and_true]
      rfl
    rw [eq]
    exact (measurableSet_singleton (α := Bool) true).preimage mp
  · simp [hx]

theorem vertex_has_incident {V : Set Site} (x : Vertex V) :
    ∃ e, (graph V).Incident x e := by
  rcases x.property with ⟨e,he⟩|⟨e,he⟩
  · exact ⟨e,Or.inl (Subtype.ext he)⟩
  · exact ⟨e,Or.inr (Subtype.ext he)⟩

def routeColorEquiv {V : Set Site} [Finite V] (dom : Domain V)
    {u v : Vertex V} {es : List (Edge V)} (route : Route (graph V) u v es) :
    (V → ZMod 2) ≃ LoopFibre (graph V) (pairMarks u v) :=
  (colorEvenEquiv dom).trans (toggleEquiv (graph V) (routeWire es) (by rw [route.boundary_wire,zero_add]))

theorem routeColorEquiv_bits {V : Set Site} [Finite V] (dom : Domain V)
    {u v : Vertex V} {es : List (Edge V)} (route : Route (graph V) u v es) (χ : V → ZMod 2) :
    (routeColorEquiv dom route χ).val=colorDiff χ+routeWire es := rfl

theorem read_lane_open {V : Set Site} (ω : Config) :
    Lane V (extColors (colorRead (readColors V ω))) 1 ⊆ openSites ω ∩ V := by
  intro x hx
  refine ⟨?_,hx.1⟩
  have b : extColors (colorRead (readColors V ω)) x=1 := hx.2
  rw [extColors_inside _ hx.1] at b
  change (if ω x then (1:ZMod 2) else 0)=1 at b
  have h : ω x=true := by
    by_contra nf
    have z : ω x=false := Bool.eq_false_of_not_eq_true nf
    rw [z] at b
    simp at b
  exact h

theorem twoHitProbability_le_laneArm {V : Set Site} [Finite V] (dom : Domain V)
    {S : Set (Vertex V)} {u v : Vertex V} {near far : Site → Prop} {good : Edge V → Prop}
    (ctx : Corridor S (fun z => z=u ∨ z=v) near far good)
    {es : List (Edge V)} (offsetRoute : Route (graph V) u v es)
    (off : ∀ e, good e → routeWire es e=0) :
    twoHitProbability (graph V) u v S ≤ (siteLaw critical).real (LaneArm V near far) := by
  apply hitProbability_le_event (routeColorEquiv dom offsetRoute)
  intro ω h _
  let χ := colorRead (readColors V ω)
  have read : (loopRead (routeColorEquiv dom offsetRoute) ω).val = colorDiff χ+routeWire es :=
    routeColorEquiv_bits dom offsetRoute χ
  rw [read] at h
  have stop (e : Edge V) (inc : (graph V).Incident u e) : ¬good e := ctx.stop u (Or.inl rfl) e inc
  have outside : u∉S := by
    intro mem
    obtain ⟨e,inc⟩ := vertex_has_incident u
    exact stop e inc (ctx.start u mem e inc)
  obtain ⟨x,hx,e,he,_,_,ending⟩ := interfaceHit_offset_white (routeWire es) h outside good
    ctx.start stop off
  obtain ⟨z,f,g,zf,zg,_,away,_,_,lane⟩ := ending
  refine ⟨_,_, ?_,?_,lane.mono (read_lane_open ω)⟩
  · exact ctx.nearby x hx e he (laneChoice (extColors χ) 1 e.val.1) lane.1.1
  · exact ctx.endpt z f g zf zg away (laneChoice (extColors χ) 1 f.val.1) lane.target_mem.1

#print axioms laneArm_measurable
#print axioms twoHitProbability_le_laneArm

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
