import KiwiLean.WordTrees.Wave53_1Centralizer

namespace KiwiLean.Wave53_1
open scoped BigOperators
variable {X : Type*} [DecidableEq X] [Fintype X]

instance (F : X → X) : Finite (EquippedSubset F) := by
  unfold EquippedSubset
  infer_instance

omit [DecidableEq X] in
theorem fixed_single_cycle (F : X → X) {x : X} (h : F x=x) :
    {x}∈cycles F := by
  have hp : x∈Function.periodicPts F := ⟨1,by decide,h⟩
  simpa only [fixed_cycleVertices h] using mem_cycles.mpr (periodic_cycleVertices hp)

theorem selected_avoids_root (F : X → X) {x : X} (h : F x=x) (C : CycleSelection F) :
    C.val⊆(cycles F).erase {x} ↔ x∉C.val.biUnion id := by
  constructor
  · intro hC hx
    obtain ⟨U,hU,hxU⟩ := Finset.mem_biUnion.mp hx
    have hr := mem_cycles.mp (fixed_single_cycle F h)
    have he := cycle_eq_of_overlap (mem_cycles.mp (C.property hU)) hr hxU (Finset.mem_singleton_self _)
    exact (Finset.mem_erase.mp (hC hU)).1 he
  · intro hn U hu
    refine Finset.mem_erase.mpr ⟨?_,C.property hu⟩
    intro he
    exact hn (Finset.mem_biUnion.mpr ⟨U,hu,he.symm ▸ Finset.mem_singleton_self x⟩)

theorem selected_card (F : X → X) (C : CycleSelection F) :
    let u := cycleSelectionEquiv F C
    (cycleSizes (u.2.val : u.1 → u.1)).card=C.val.card := by
  dsimp only
  have eq := congrArg Finset.card (cycle_selection_map F C)
  rw [cycleSizes,Multiset.card_map]
  change (cycles ((cycleSelectionEquiv F C).2.val : ((cycleSelectionEquiv F C).1 : Type _) → _)).card=_
  simpa only [Finset.card_map] using eq

theorem root_equipped_sum (F : X → X) {x : X} (hf : F x=x) :
    letI := Fintype.ofFinite (EquippedSubset F)
    (if Function.periodicPts F={x} then (1:ℤ) else 0) =
      ∑ u : EquippedSubset F, if x∉u.1 then (-1:ℤ)^(cycleSizes (u.2.val : u.1 → u.1)).card else 0 := by
  classical
  let _ : Fintype (EquippedSubset F) := Fintype.ofFinite _
  rw [root_mobius F hf,←Finset.sum_filter]
  let K := ((cycles F).erase {x}).powerset
  let R := (Finset.univ : Finset (EquippedSubset F)).filter (fun u => x∉u.1)
  change (∑ C∈K,(-1:ℤ)^C.card)=
    ∑ u∈R,(-1:ℤ)^(cycleSizes (u.2.val : u.1 → u.1)).card
  let e := cycleSelectionEquiv F
  have memK (C : Finset (Finset X)) : C∈K ↔ C⊆(cycles F).erase {x} := Finset.mem_powerset
  let lift : ∀ C∈K, CycleSelection F := fun C h =>
    ⟨C,fun _ hc => (Finset.mem_erase.mp ((memK C).mp h hc)).2⟩
  refine Finset.sum_bij (fun C h => e (lift C h)) ?_ ?_ ?_ ?_
  · intro C h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (selected_avoids_root F hf (lift C h)).mp ((memK C).mp h)⟩
  · intro C hC D hD h
    exact congrArg Subtype.val (e.injective h)
  · intro u hu
    have he : (e.symm u).val ∈K := (memK _).mpr ((selected_avoids_root F hf (e.symm u)).mpr (by
      have h := (Finset.mem_filter.mp hu).2
      change x∉(e (e.symm u)).1
      rwa [Equiv.apply_symm_apply]))
    exact ⟨_,he,e.apply_symm_apply u⟩
  · intro C hC
    rw [selected_card F (lift C hC)]

#print axioms root_equipped_sum
end KiwiLean.Wave53_1
