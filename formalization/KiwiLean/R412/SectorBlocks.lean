import KiwiLean.R412.SectorGuard

/-!
# R412: distinct physical names in a chart block

Enumerating a subset of a cluster's outgoing links never
repeats a physical edge. No outgoing name is a short name.
Thus the two side tests follow entry by entry in a stay or
in either half of a hop.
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

namespace Plot

variable {T} (P : T.Plot I) [Fintype X] {l m : Rays S} {c : C}

variable [Fintype I] [Nonempty I]

theorem same_pair (hx : T.tag x = c) (hy : T.tag y = c)
    (he : T.sectors.atNode c e) (hf : T.sectors.atNode c f) (hn : e ≠ f) :
    P.scheme.sheet.BothSides (P.ready.plan.leg e x y) (P.ready.plan.leg f x y) := by
  have ha : matchesEnd T c x x := .inr ⟨hx,.inr rfl⟩
  have hb : matchesEnd T c y y := .inr ⟨hy,.inr rfl⟩
  exact ⟨P.side_guard he hf hn ha hb,P.side_guard hf he hn.symm ha hb⟩

theorem block (hx : T.tag x = c) (hy : T.tag y = c) {U : Finset (Rays S)}
    (hU : U ⊆ StarData.outgoing T.atlas c) :
    (P.ready.plan.block c U x y).Pairwise P.scheme.sheet.BothSides := by
  rw [StarPlan.block,StarPlan.shortWord,List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (show (P.ready.plan.short c).toList.Pairwise (· ≠ ·)
      from nodup_toList _)
    intro e f he hf hn
    exact P.same_pair hx hy (P.ready.short_iff.mp (mem_toList.mp he)).2
      (P.ready.short_iff.mp (mem_toList.mp hf)).2 hn
  · refine List.Pairwise.imp_of_mem ?_ (show U.toList.Pairwise (· ≠ ·) from nodup_toList _)
    intro l m hl hm hn
    have hu := hU (mem_toList.mp hl)
    have hv := hU (mem_toList.mp hm)
    exact P.same_pair hx hy (P.ready.right_name hu) (P.ready.right_name hv)
      (fun he => hn (P.ready.one c hu hv he))
  intro a ha b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  exact P.same_pair hx hy (P.ready.short_iff.mp (mem_toList.mp he)).2
    (P.ready.right_name (hU (mem_toList.mp hl)))
    (fun h => P.ready.fresh l c (h ▸ mem_toList.mp he))

omit [Fintype I] [Nonempty I] [Fintype X] in
theorem side_item {a : E × X × X} (h : a ∈ P.ready.plan.side l x y) :
    T.sectors.atNode (T.atlas.graph.src l) a.1 ∧ a.1 ≠ P.ready.plan.long l ∧
      a = P.ready.plan.leg a.1 x y := by
  obtain ⟨hh,hx,hy⟩ := P.ready.plan.mem_block.mp h
  refine ⟨?_,?_,Prod.ext rfl (Prod.ext hx hy)⟩
  · rcases hh with ha|⟨m,hm,he⟩
    · exact (P.ready.short_iff.mp ha).2
    rw [← he]
    exact P.ready.right_name (mem_erase.mp hm).2
  rcases hh with ha|⟨m,hm,he⟩
  · exact fun hn => P.ready.fresh l _ (hn ▸ ha)
  obtain ⟨hn,hb⟩ := mem_erase.mp hm
  intro hu
  exact hn (P.ready.one _ hb (Grounded.outgoing_iff.mpr rfl) (he.trans hu))

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
