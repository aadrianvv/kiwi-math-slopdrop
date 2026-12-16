import KiwiLean.R404.TriangularReservoirLargeAssembly

/-! A crossing between the two inner cores can be attached to the
arbitrary open annular circuits by cutting its first exits on each
side. The initial link is cut only at its contact with the outer circuit. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace ReservoirGeometry

variable {ι J : Type*} (G : ReservoirGeometry ι) (G₀ : ReservoirGeometry J)

theorem boundary_link_of_inner_walk {j k : J} (hjk : j ≠ k)
    {S : Set Site} {x y : Site} (hx : x ∈ G₀.interior j) (hy : y ∈ G₀.interior k)
    (hxy : Walk S x y) :
    ∃ b ∈ G₀.boundary j, ∃ d ∈ G₀.boundary k, Walk S b d := by
  have E := G₀.disjoint hjk
  have hy' : y ∉ G₀.interior j := fun h => Set.disjoint_left.mp E h hy
  have hx' : x ∉ G₀.interior k := fun h => Set.disjoint_left.mp E hx h
  rcases hxy.stay_or_first_exit hx with hstay | ⟨u,b,hu,hub,hbs,hbi⟩
  · exact (hy' hstay.target_mem.2).elim
  rcases hxy.symm.stay_or_first_exit hy with hstay | ⟨v,d,hv,hvd,hds,hdi⟩
  · exact (hx' hstay.target_mem.2).elim
  have hb := G₀.separates j hu.target_mem.2 hub hbi
  have hd := G₀.separates k hv.target_mem.2 hvd hdi
  have hxb := (hu.mono Set.inter_subset_left).tail hub hbs
  have hyd := (hv.mono Set.inter_subset_left).tail hvd hds
  exact ⟨b,hb,d,hd,hxb.symm.trans (hxy.trans hyd)⟩

theorem boundary_escape_of_inner_walk {i : ι} {j : J} {ω : Config} {x y : Site}
    (hSub : G₀.interior j ⊆ G.interior i)
    (hx : x ∈ G₀.interior j) (hy : y ∉ G.interior i)
    (hxy : Walk (openSites ω) x y) :
    ∃ b ∈ G₀.boundary j, ∃ z ∉ G.interior i, Walk (openSites ω) b z := by
  rcases hxy.stay_or_first_exit hx with hstay | ⟨u,b,hu,hub,hbs,hbi⟩
  · exact (hy (hSub hstay.target_mem.2)).elim
  have hb := G₀.separates j hu.target_mem.2 hub hbi
  have hxb := (hu.mono Set.inter_subset_left).tail hub hbs
  exact ⟨b,hb,y,hy,hxb.symm.trans hxy⟩

theorem outer_wiredMass_ge_of_inner_grid_crossings {m t l : ℕ} (ht : 20 ≤ t) (o : Site)
    {i : ι} (hFin : (G.interior i).Finite) (hScale : 100*(m+1)*t ≤ l)
    (hCover : boxAround o (l/10) ⊆ G.interior i)
    (C : (a : Fin (m+1) × Fin (m+1)) → AnnularCandidate (translatedReservoirArrayCenter o t a) t)
    (A : Fin (m+1) × Fin (m+1) → Finset Site) {ω : Config} (u : ℕ)
    (hCores : ∀ a, (A a : Set Site) ⊆ boxAround (translatedReservoirArrayCenter o t a) (t/20))
    (hOpen : ∀ a, (C a).boundary ⊆ openSites ω)
    (hStart : ∃ x ∈ boxAround (translatedReservoirArrayCenter (m := m+1) o t (0,0)) (t/4),
      ∃ y ∉ G.interior i, Walk (openSites ω) x y)
    (hBridge : ∀ j k : Fin (m+1) × Fin (m+1), reservoirArrayStep j k → ∃ x ∈ boxAround (translatedReservoirArrayCenter o t j) (t/4),
      ∃ y ∈ boxAround (translatedReservoirArrayCenter o t k) (t/4),
      Walk (openSites ω ∩ G.interior i) x y)
    (hArms : ∀ a, u ≤ fullPlaneArmCount (A a) (3*t) ω) :
    (m+1)^2*u ≤ G.wiredMass i (G.restrictBits ω i) := by
  let G₀ := translatedReservoirArrayGeometry o (show 0 < t by omega) hScale
    (fun h => G.origin_visible i (hCover h)) C
  have hi (a : Fin (m+1) × Fin (m+1)) : G₀.interior a ⊆ G.interior i :=
    (C a).inside_subset_box.trans ((translatedReservoirArrayBox_subset o hScale a).trans hCover)
  refine G.outer_wiredMass_ge_of_grid_circuits ht o hFin hScale hCover C A u hCores hOpen ?_ ?_ hArms
  · obtain ⟨x,hx,y,hy,hw⟩ := hStart
    exact G.boundary_escape_of_inner_walk G₀ (hi (0,0)) ((C (0,0)).inner_box_inside ht hx) hy hw
  · intro j k hstep
    have hne : j ≠ k := by
      intro he
      subst k
      rcases hstep with h | h <;> omega
    obtain ⟨x,hx,y,hy,hw⟩ := hBridge j k hstep
    exact G₀.boundary_link_of_inner_walk hne ((C j).inner_box_inside ht hx)
      ((C k).inner_box_inside ht hy) hw

#print axioms outer_wiredMass_ge_of_inner_grid_crossings

end ReservoirGeometry
end KiwiLean.R404.Triangular
