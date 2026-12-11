import KiwiLean.WordTrees.Wave53_1Selected

namespace KiwiLean.Wave53_1
open Function
variable {A X : Type*} [DecidableEq A] [DecidableEq X] [Fintype A] [Fintype X]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem isOrbitCycle_map (e : A ↪ X) {f : A → A} {g : X → X}
    (h : Semiconj e f g) (C : Finset A) :
    IsOrbitCycle g (C.map e) ↔ IsOrbitCycle f C := by
  constructor
  · rintro ⟨hN,hM,hReach⟩
    refine ⟨Finset.map_nonempty.mp hN,?_,?_⟩
    · intro x hx
      have hx' : e x∈C.map e := Finset.mem_map.mpr ⟨x,hx,rfl⟩
      have hv : g (e x)∈C.map e := hM hx'
      rw [←h x] at hv
      exact Finset.mem_map' (f := e) |>.mp hv
    · intro a ha b hb
      obtain ⟨n,hn⟩ := hReach (e a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
        (e b) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
      exact ⟨n,e.injective (((h.iterate_right n) a).trans hn)⟩
  · rintro ⟨hN,hM,hReach⟩
    refine ⟨Finset.map_nonempty.mpr hN,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨f a,hM ha,h a⟩
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨n,hn⟩ := hReach x hx y hy
      exact ⟨n,((h.iterate_right n) x).symm.trans (congrArg e hn)⟩

omit [DecidableEq A] in
theorem cycles_map_range (e : A ↪ X) {f : A → A} {g : X → X}
    (h : Semiconj e f g) :
    (cycles f).map (Finset.mapEmbedding e).toEmbedding =
      (cycles g).filter (fun C => ∀ x∈C, x∈Set.range e) := by
  classical
  ext C
  constructor
  · intro hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hC
    refine Finset.mem_filter.mpr ⟨mem_cycles.mpr ((isOrbitCycle_map e h D).mpr (mem_cycles.mp hD)),?_⟩
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨a,rfl⟩
  · intro hC
    obtain ⟨hC,hR⟩ := Finset.mem_filter.mp hC
    let D := Finset.univ.filter fun a => e a∈C
    have hD : D.map e=C := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp ha).2
      · intro hx
        obtain ⟨a,rfl⟩ := hR x hx
        exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    refine Finset.mem_map.mpr ⟨D,mem_cycles.mpr ((isOrbitCycle_map e h D).mp ?_),hD⟩
    rw [hD]
    exact mem_cycles.mp hC

theorem cycle_subset_biUnion (F : X → X) (C : CycleSelection F) :
    (cycles F).filter (fun D => D⊆C.val.biUnion id)=C.val := by
  classical
  ext D
  constructor
  · intro hD
    obtain ⟨hD,hsub⟩ := Finset.mem_filter.mp hD
    obtain ⟨x,hx⟩ := (mem_cycles.mp hD).1
    obtain ⟨E,hE,hxE⟩ := Finset.mem_biUnion.mp (hsub hx)
    have ee := cycle_eq_of_overlap (mem_cycles.mp hD) (mem_cycles.mp (C.property hE)) hx hxE
    exact ee ▸ hE
  · intro hD
    exact Finset.mem_filter.mpr ⟨C.property hD,fun _ hx => Finset.mem_biUnion.mpr ⟨D,hD,hx⟩⟩

theorem cycle_selection_map (F : X → X) (C : CycleSelection F) :
    let a := cycleSelectionEquiv F C
    (cycles (a.2.val : a.1 → a.1)).map (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding = C.val := by
  dsimp only
  let a := cycleSelectionEquiv F C
  let e : a.1 ↪ X := Function.Embedding.subtype _
  have h : Semiconj e a.2.val F := fun x => (a.2.property x).symm
  have hp := cycles_map_range e h
  have hs : ∀ x, x∈Set.range e ↔ x∈a.1 := by
    intro x
    exact ⟨fun ⟨z,hz⟩ => hz ▸ z.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hp]
  have hshape : (cycles F).filter (fun D => ∀ x∈D, x∈Set.range e) =
      (cycles F).filter (fun D => D⊆C.val.biUnion id) := by
    ext D
    simp only [Finset.mem_filter,hs]
    rfl
  rw [hshape,cycle_subset_biUnion]

#print axioms cycle_selection_map
end KiwiLean.Wave53_1
