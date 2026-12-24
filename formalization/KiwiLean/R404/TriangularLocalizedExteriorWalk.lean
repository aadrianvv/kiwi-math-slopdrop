import KiwiLean.R404.SeededReservoirGeometry
import KiwiLean.R404.TriangularReservoirShell

/-! R404 §8: reroute open paths around the withheld regions without
leaving the rectangle of the literal joining requirement. Only a
reservoir whose interior meets the rectangle needs its full
boundary in that rectangle. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular.ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem walk_exterior_in_window {ω : Config} (hopen : G.BoundariesOpen ω)
    {A : Set Site} (hWindow : ∀ i ⦃x⦄, x ∈ G.interior i → x ∈ A → G.boundary i ⊆ A)
    {u v : Site} (hu : u ∈ G.exterior) (hv : v ∈ G.exterior)
    (h : Walk (openSites ω ∩ A) u v) :
    Walk (G.exteriorSites ω ∩ A) u v := by
  suffices H : (v ∈ G.exterior → Walk (G.exteriorSites ω ∩ A) u v) ∧
      ∀ i, v ∈ G.interior i → ∃ c ∈ G.boundary i, Walk (G.exteriorSites ω ∩ A) u c from H.1 hv
  clear hv
  obtain ⟨huA,hpath⟩ := h
  induction hpath with
  | refl =>
    exact ⟨fun h => Walk.refl ⟨⟨huA.1,h⟩,huA.2⟩,fun i hi => (hu i hi).elim⟩
  | @tail x y hbefore he ih =>
    refine ⟨?_,?_⟩
    · intro hy
      by_cases hx : x ∈ G.exterior
      · exact (ih.1 hx).tail he.1 ⟨⟨he.2.1,hy⟩,he.2.2⟩
      · have : ∃ i, x ∈ G.interior i := by
          simpa only [mem_exterior_iff,not_forall,not_not] using hx
        obtain ⟨i,hxi⟩ := this
        have hxU : x ∈ openSites ω ∩ A := Walk.target_mem ⟨huA,hbefore⟩
        have hyC := G.separates i hxi he.1 (hy i)
        obtain ⟨a,ha,hprev⟩ := ih.2 i hxi
        refine hprev.trans ((G.connected i ha hyC).mono ?_)
        intro z hz
        exact ⟨⟨hopen i hz,G.boundary_subset_exterior i hz⟩,hWindow i hxi hxU.2 hz⟩
    · intro i hy
      by_cases hx : x ∈ G.interior i
      · exact ih.2 i hx
      · have hxC := G.separates i hy (adjacent_symm he.1) hx
        exact ⟨x,hxC,ih.1 (G.boundary_subset_exterior i hxC)⟩

/-- A visible path in a rectangle can be transferred to any color
configuration agreeing on the finite visible box that contains the
rectangle. -/
theorem exteriorWalk_transfer {ω ω' : Config} {A : Set Site} {b : ℕ}
    (hread : EqOn ω ω' (G.visibleBox b)) (hA : A ⊆ {x | siteRadius x ≤ b})
    {u v : Site} (h : Walk (G.exteriorSites ω ∩ A) u v) :
    Walk (openSites ω' ∩ A) u v := by
  have H : G.exteriorSites ω ∩ A ⊆ openSites ω' ∩ A := by
    intro z hz
    exact ⟨(hread ⟨hz.1.2,hA hz.2⟩).symm.trans hz.1.1,hz.2⟩
  exact h.mono H

#print axioms walk_exterior_in_window
#print axioms exteriorWalk_transfer

end KiwiLean.R404.Triangular.ReservoirGeometry

