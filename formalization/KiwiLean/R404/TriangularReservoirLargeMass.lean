import KiwiLean.R404.TriangularReservoirGainGeometry

/-! Disjoint small wired reservoirs attached to a larger wired circuit
give additive lower bounds on the actual count of its connected sites. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped BigOperators

namespace KiwiLean.R404.Triangular
namespace ReservoirGeometry

variable {ι J : Type*} [Fintype J] (G : ReservoirGeometry ι) (G₀ : ReservoirGeometry J)

theorem mem_wiredCluster_of_escape {i : ι} {ω : Config} {x y : Site}
    (hx : x ∈ G.interior i) (hy : y ∉ G.interior i)
    (hxy : Walk (openSites ω) x y) :
    x ∈ G.wiredCluster i (G.restrictBits ω i) := by
  rcases hxy.stay_or_first_exit hx with hstay | ⟨u,v,hu,huv,_,hvi⟩
  · exact (hy hstay.target_mem.2).elim
  · have hb := G.separates i hu.target_mem.2 huv hvi
    have hu' : Walk (G.wiredSites i (G.restrictBits ω i)) x u :=
      hu.mono (by intro z hz; exact Or.inr ⟨hz.2,hz.1⟩)
    exact ⟨hx,v,hb,(hu'.tail huv (Or.inl hb)).symm⟩

omit [Fintype J] in
theorem smallWiredCluster_subset_of_attachment {i : ι} {j : J} {ω : Config}
    (hInt : G₀.interior j ⊆ G.interior i) (hBdry : G₀.boundary j ⊆ G.interior i)
    (hOpen : G₀.boundary j ⊆ openSites ω)
    (hAttach : ∃ c ∈ G₀.boundary j, c ∈ G.wiredCluster i (G.restrictBits ω i)) :
    G₀.wiredCluster j (G₀.restrictBits ω j) ⊆ G.wiredCluster i (G.restrictBits ω i) := by
  obtain ⟨z,hz,_,v,hv,hvZ⟩ := hAttach
  rintro x ⟨hx,w,hw,hwX⟩
  have hwires : G₀.wiredSites j (G₀.restrictBits ω j) ⊆ G.wiredSites i (G.restrictBits ω i) := by
    rintro u (hu | ⟨hu,hop⟩)
    · exact Or.inr ⟨hBdry hu,hOpen hu⟩
    · exact Or.inr ⟨hInt hu,hop⟩
  refine ⟨hInt hx,v,hv,hvZ.trans ?_⟩
  exact ((G₀.connected j hz hw).mono (fun _ hu => hwires (Or.inl hu))).trans (hwX.mono hwires)

theorem sum_armCounts_le_outer_wiredMass {i : ι} (hFin : (G.interior i).Finite)
    (A : J → Finset Site) (r : J → ℕ) {ω : Config}
    (hInt : ∀ j, G₀.interior j ⊆ G.interior i)
    (hBdry : ∀ j, G₀.boundary j ⊆ G.interior i)
    (hOpen : G₀.BoundariesOpen ω)
    (hAttach : ∀ j, ∃ c ∈ G₀.boundary j, c ∈ G.wiredCluster i (G.restrictBits ω i))
    (hCores : ∀ j, ∀ x ∈ A j, x ∈ G₀.interior j ∧
      ∀ y ∈ G₀.interior j, latticeDist x y < r j) :
    (∑ j, fullPlaneArmCount (A j) (r j) ω) ≤ G.wiredMass i (G.restrictBits ω i) := by
  classical
  let T (j : J) := (A j).filter fun x => x ∈ G₀.wiredCluster j (G₀.restrictBits ω j)
  let S := Finset.univ.biUnion T
  have hd : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint T := by
    intro j _ k _ hne
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hj := (Finset.mem_filter.mp hx).2.1
    have hk := (Finset.mem_filter.mp hy).2.1
    exact Set.disjoint_left.mp (G₀.disjoint hne) hj hk
  have he : S.card = ∑ j, (T j).card := card_biUnion hd
  have hc : (S : Set Site) ⊆ G.wiredCluster i (G.restrictBits ω i) := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (show x ∈ S from hx)
    exact G.smallWiredCluster_subset_of_attachment G₀ (hInt j) (hBdry j) (hOpen j)
      (hAttach j) (Finset.mem_filter.mp hj).2
  have hk := Set.ncard_le_ncard hc (hFin.subset fun _ hw => hw.1)
  rw [Set.ncard_coe_finset,he] at hk
  exact (sum_le_sum (fun j _ => G₀.fullPlaneArmCount_le_centralMass (A j) (r j)
    (hCores j) ω)).trans hk

theorem outer_wiredMass_tail_of_armEvents {i : ι} (hFin : (G.interior i).Finite)
    (A : J → Finset Site) (r : J → ℕ) (u : J → ℕ) (E : Set Config)
    (p : Set.Icc (0 : ℝ) 1) (hInt : ∀ j, G₀.interior j ⊆ G.interior i)
    (hBdry : ∀ j, G₀.boundary j ⊆ G.interior i)
    (hOpen : ∀ ω ∈ E, G₀.BoundariesOpen ω)
    (hAttach : ∀ ω ∈ E, ∀ j, ∃ c ∈ G₀.boundary j, c ∈ G.wiredCluster i (G.restrictBits ω i))
    (hCores : ∀ j, ∀ x ∈ A j, x ∈ G₀.interior j ∧
      ∀ y ∈ G₀.interior j, latticeDist x y < r j)
    (hArms : ∀ ω ∈ E, ∀ j, u j ≤ fullPlaneArmCount (A j) (r j) ω) :
    (siteLaw p).real E ≤ (G.wiredMassLaw i p).real {n | (∑ j,u j) ≤ n} := by
  have : Finite (G.interior i) := hFin.to_subtype
  let W : Set (G.interior i → Bool) := {b | (∑ j,u j) ≤ G.wiredMass i b}
  have hw : MeasurableSet W := (to_countable W).measurableSet
  have hTail : MeasurableSet {n : ℕ | (∑ j,u j) ≤ n} := (to_countable _).measurableSet
  rw [wiredMassLaw,map_measureReal_apply (measurable_of_countable _) hTail]
  change (siteLaw p).real E ≤ (G.interiorLaw i p).real W
  rw [← (G.measurePreserving_restrictBits i p).map_eq,
    map_measureReal_apply (G.measurePreserving_restrictBits i p).measurable hw]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact (sum_le_sum (fun j _ => hArms ω hω j)).trans
    (G.sum_armCounts_le_outer_wiredMass G₀ hFin A r hInt hBdry (hOpen ω hω) (hAttach ω hω) hCores)

#print axioms sum_armCounts_le_outer_wiredMass
#print axioms outer_wiredMass_tail_of_armEvents

end ReservoirGeometry
end KiwiLean.R404.Triangular
