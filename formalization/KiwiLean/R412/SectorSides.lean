import KiwiLean.R412.SectorBlocks

/-!
# R412: the two sides of every actual hop

The middle leg spans the long link. A leg in either side block
shares the corresponding sample, and its other point is a gate
in that cluster. This is precisely the single-end guard. Pairs
of legs across the two outer blocks use the gate splice.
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

theorem hop_left (h : T.atlas.graph.src l = T.tag x) {a : E × X × X}
    (ha : a ∈ P.ready.plan.side l x (T.atlas.gate l)) (y : X) :
    P.scheme.sheet.BothSides a (P.ready.plan.leg (P.ready.plan.long l) x y) := by
  obtain ⟨he,hn,hh⟩ := P.side_item ha
  have hf := T.sectors.goes l
  have hu : matchesEnd T (T.atlas.graph.src l) x x := .inr ⟨h.symm,.inr rfl⟩
  have ht : T.auxiliary (T.atlas.gate l) := T.auxiliary_port _
  rw [hh]
  exact ⟨P.side_guard he hf hn hu (.inl ht),
    P.side_guard hf he hn.symm hu (.inr ⟨T.atlas.gate_tag _,.inl ht⟩)⟩

theorem hop_right (h : T.atlas.graph.dst l = T.tag y) {a : E × X × X}
    (ha : a ∈ P.ready.plan.side (T.atlas.rev l) (T.atlas.head l) y) (x : X) :
    P.scheme.sheet.BothSides (P.ready.plan.leg (P.ready.plan.long l) x y) a := by
  obtain ⟨he,hn,hh⟩ := P.side_item ha
  have hf := T.sectors.goes (T.atlas.rev l)
  have hu : matchesEnd T (T.atlas.graph.src (T.atlas.rev l)) y y :=
    .inr ⟨((T.atlas.src_rev _).trans h).symm,.inr rfl⟩
  have ht : T.auxiliary (T.atlas.head l) := T.auxiliary_port _
  rw [hh,← P.ready.plan.reverse l]
  exact ⟨P.side_guard hf he hn.symm (.inr ⟨T.atlas.gate_tag _,.inl ht⟩) hu,
    P.side_guard he hf hn (.inl ht) hu⟩

theorem hop (hp : T.atlas.path x y (.single l)) :
    (P.ready.plan.hop l x y).Pairwise P.scheme.sheet.BothSides := by
  rw [StarPlan.hop,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨P.block hp.1.symm (T.atlas.gate_tag _) (erase_subset ..),List.pairwise_singleton ..,?_⟩,
    P.block (T.atlas.gate_tag _) ((T.atlas.src_rev _).trans hp.2).symm (erase_subset ..),?_⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact P.hop_left hp.1 ha y
  intro a ha b hb
  rcases List.mem_append.mp ha with ha|ha
  · apply Sheet.splice (S := P.scheme.sheet)
    · rw [(P.ready.plan.mem_block.mp ha).2.2]
      exact P.gate_pin _ _
    rw [(P.ready.plan.mem_block.mp hb).2.1]
    exact P.gate_pin _ (T.atlas.rev l)
  obtain rfl := List.mem_singleton.mp ha
  exact P.hop_right hp.2 hb x

theorem sides : StarPlan.LocalSides (S := P.scheme.sheet) P.scheme.plan := by
  intro x y o hp
  apply (P.scheme.sheet.sides_iff (P.ready.plan.word x y (localRoute o))).mpr
  cases o with
  | none => exact P.block (c := T.tag x) rfl (Eq.symm hp) (Subset.refl _)
  | some l => exact P.hop hp

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
