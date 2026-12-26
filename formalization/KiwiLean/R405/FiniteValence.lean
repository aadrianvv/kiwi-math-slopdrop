import Mathlib.Topology.Separation.Hausdorff

/-! # R405: valence of the forward map at singular fibers

A finite bound on the number of preimages of every point in a dense set extends across
all exceptional values of an open map with Hausdorff source. In the Schwarz-germ surface
this is applied to advancement, with the generic bound `d²`. No local compactness,
second countability, or properness of the advancement map is needed. -/

namespace KiwiLean.R405

open Set

/-- A cardinal bound on the entire fiber, including when its finiteness is not yet known. -/
def FiberAtMost {X Y : Type*} (f : X → Y) (y : Y) (d : ℕ) : Prop :=
  ∀ a : Fin (d + 1) → X, (∀ i, f (a i) = y) → ¬ Function.Injective a

/-- Finite valence at generic values suffices for finite valence everywhere. -/
theorem finite_valence_of_dense {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) {G : Set Y} (hG : Dense G)
    {d : ℕ} (h : ∀ y ∈ G, FiberAtMost f y d) (y : Y) : FiberAtMost f y d := by
  intro a ha hai
  obtain ⟨U, hU, hdis⟩ := (Set.finite_range a).t2_separation
  let V : Fin (d + 1) → Set Y := fun i => f '' U (a i)
  have hopen : IsOpen (⋂ i, V i) :=
    isOpen_iInter_of_finite fun i => hf _ (hU (a i)).2
  have hy : y ∈ ⋂ i, V i :=
    mem_iInter.mpr fun i => ⟨a i, (hU (a i)).1, ha i⟩
  obtain ⟨z, hzG, hz⟩ := hG.exists_mem_open hopen ⟨y, hy⟩
  have hpre (i : Fin (d + 1)) : ∃ w, w ∈ U (a i) ∧ f w = z := mem_iInter.mp hz i
  choose w hw hfw using hpre
  apply h z hzG w hfw
  intro i j hij
  by_contra hne
  have hd := hdis (Set.mem_range_self i) (Set.mem_range_self j) (hai.ne hne)
  exact Set.disjoint_left.mp hd (hw i) (hij ▸ hw j)

#print axioms finite_valence_of_dense

end KiwiLean.R405
