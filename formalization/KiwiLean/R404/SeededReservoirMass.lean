import KiwiLean.R404.SeededReservoirGeometry
import Mathlib.Data.Set.Card.Arithmetic

/-! Cardinality form of gluing for a finite forced configuration. -/

noncomputable section
open Set
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} [Fintype ι] (G : ReservoirGeometry ι)

theorem seededMass_eq_visible_add_hidden_of_finite {ω : Config} (hopen : G.BoundariesOpen ω)
    {seed : Site} (hseed : seed ∈ G.exterior) (hf : {x | Walk (openSites ω) seed x}.Finite) :
    {x | Walk (openSites ω) seed x}.ncard =
      {x | Walk (G.exteriorSites ω) seed x}.ncard +
      ∑ i : ι, if (∃ c ∈ G.boundary i, Walk (G.exteriorSites ω) seed c) then
        (G.wiredCluster i (G.restrictBits ω i)).ncard else 0 := by
  let E : Set Site := {x | Walk (G.exteriorSites ω) seed x}
  let W (i : ι) : Set Site :=
    if (∃ c ∈ G.boundary i, Walk (G.exteriorSites ω) seed c) then
      G.wiredCluster i (G.restrictBits ω i) else ∅
  have hset : {x | Walk (openSites ω) seed x} = E ∪ ⋃ i, W i :=
    G.seededCluster_eq_glued hopen hseed
  have hW (i : ι) : W i ⊆ G.interior i := by
    intro x hx
    dsimp only [W] at hx
    split_ifs at hx with ha
    · exact hx.1
    · exact (Set.notMem_empty _ hx).elim
  have he : E.Finite := hf.subset (by rw [hset]; exact subset_union_left)
  have hut : (⋃ i, W i).Finite := hf.subset (by rw [hset]; exact subset_union_right)
  have hfw (i : ι) : (W i).Finite := hut.subset (subset_iUnion W i)
  have hp : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun i j hij => (G.disjoint hij).mono (hW i) (hW j)
  have hdis : Disjoint E (⋃ i, W i) := by
    apply Set.disjoint_left.mpr
    intro x hxe hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (show Walk (G.exteriorSites ω) seed x from hxe).target_mem.2 i (hW i hi)
  rw [hset, Set.ncard_union_eq hdis he hut, Set.ncard_iUnion_of_finite hfw hp, finsum_eq_sum_of_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold W
  split_ifs <;> simp

theorem seededMass_eq_visible_add_hidden {ω : Config} (hopen : G.BoundariesOpen ω)
    {seed : Site} (hseed : seed ∈ G.exterior) (hsupp : (openSites ω).Finite) :
    {x | Walk (openSites ω) seed x}.ncard =
      {x | Walk (G.exteriorSites ω) seed x}.ncard +
      ∑ i : ι, if (∃ c ∈ G.boundary i, Walk (G.exteriorSites ω) seed c) then
        (G.wiredCluster i (G.restrictBits ω i)).ncard else 0 :=
  G.seededMass_eq_visible_add_hidden_of_finite hopen hseed
    (hsupp.subset fun x hx => (show Walk (openSites ω) seed x from hx).target_mem)

#print axioms seededMass_eq_visible_add_hidden_of_finite
#print axioms seededMass_eq_visible_add_hidden
end KiwiLean.R404.Triangular.ReservoirGeometry
