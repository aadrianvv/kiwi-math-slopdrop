import KiwiLean.R404.TriangularReservoirLargeConnect
import KiwiLean.R404.TriangularArmTranslation

/-! Exact center translation and the upper-tail mass implication for
literal annular circuits in the regular m-by-m grid. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

def translatedReservoirArrayCenter {m : ℕ} (o : Site) (t : ℕ) (a : Fin m × Fin m) :=
  o + reservoirArrayCenter t a

theorem translatedReservoirArrayBox_subset {m t l : ℕ} (o : Site) (h : 100*m*t ≤ l)
    (a : Fin m × Fin m) :
    boxAround (translatedReservoirArrayCenter o t a) t ⊆ boxAround o (l/10) := by
  intro x hx
  have he : o + (x-o) = x := by abel
  have he0 : o+0 = o := add_zero _
  change latticeDist (o+reservoirArrayCenter t a) x ≤ t at hx
  rw [← he,latticeDist_add_left] at hx
  have H := reservoirArrayBox_subset_central h a (show x-o ∈ boxAround _ _ from hx)
  change latticeDist o x ≤ l/10
  rw [← he0,← he,latticeDist_add_left]
  exact H

theorem translatedReservoirArrayBox_disjoint {m t : ℕ} (o : Site) (ht : 0 < t) :
    Pairwise (fun a b : Fin m × Fin m =>
      Disjoint (boxAround (translatedReservoirArrayCenter o t a) t)
        (boxAround (translatedReservoirArrayCenter o t b) t)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : o + (x-o) = x := by abel
  change latticeDist (o+reservoirArrayCenter t a) x ≤ t at hx
  change latticeDist (o+reservoirArrayCenter t b) x ≤ t at hy
  rw [← he,latticeDist_add_left] at hx hy
  exact Set.disjoint_left.mp (reservoirArrayCenter_disjoint ht hab) hx hy

def translatedReservoirArrayGeometry {m t l : ℕ} (o : Site) (ht : 0 < t)
    (hScale : 100*m*t ≤ l) (hOrigin : 0 ∉ boxAround o (l/10))
    (C : (a : Fin m × Fin m) → AnnularCandidate (translatedReservoirArrayCenter o t a) t) :
    ReservoirGeometry (Fin m × Fin m) :=
  contourReservoirGeometry (fun a => (C a).val) (translatedReservoirArrayCenter o t)
    (fun a => boxAround (translatedReservoirArrayCenter o t a) t)
    (translatedReservoirArrayBox_disjoint o ht) (fun a => (C a).inside_subset_box)
    (fun a => (C a).boundary_subset_box)
    (fun a h => hOrigin (translatedReservoirArrayBox_subset o hScale a h))

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem outer_wiredMass_ge_of_grid_circuits {m t l : ℕ} (ht : 20 ≤ t) (o : Site)
    {i : ι} (hFin : (G.interior i).Finite) (hScale : 100*(m+1)*t ≤ l)
    (hCover : boxAround o (l/10) ⊆ G.interior i)
    (C : (a : Fin (m+1) × Fin (m+1)) → AnnularCandidate (translatedReservoirArrayCenter o t a) t)
    (A : Fin (m+1) × Fin (m+1) → Finset Site) {ω : Config} (u : ℕ)
    (hCores : ∀ a, (A a : Set Site) ⊆ boxAround (translatedReservoirArrayCenter o t a) (t/20))
    (hOpen : ∀ a, (C a).boundary ⊆ openSites ω)
    (hStart : ∃ x ∈ (C (0,0)).boundary, ∃ y ∉ G.interior i, Walk (openSites ω) x y)
    (hBridge : ∀ j k, reservoirArrayStep j k → ∃ x ∈ (C j).boundary, ∃ y ∈ (C k).boundary,
      Walk (openSites ω ∩ G.interior i) x y)
    (hArms : ∀ a, u ≤ fullPlaneArmCount (A a) (3*t) ω) :
    (m+1)^2*u ≤ G.wiredMass i (G.restrictBits ω i) := by
  let G₀ := translatedReservoirArrayGeometry o (show 0 < t by omega) hScale
    (fun h => G.origin_visible i (hCover h)) C
  have hC (a : Fin (m+1) × Fin (m+1)) :=
    (translatedReservoirArrayBox_subset o hScale a).trans hCover
  have hInt : ∀ a, G₀.interior a ⊆ G.interior i := fun a => (C a).inside_subset_box.trans (hC a)
  have hBdry : ∀ a, G₀.boundary a ⊆ G.interior i := fun a => (C a).boundary_subset_box.trans (hC a)
  have hOp : G₀.BoundariesOpen ω := hOpen
  have hAtt := G.outer_attachment_of_array_bridges G₀ hBdry hOp hStart hBridge
  have hh (a) (x) (hx : x ∈ A a) : x ∈ G₀.interior a ∧
      ∀ y ∈ G₀.interior a, latticeDist x y < 3*t := by
    have H := hCores a hx
    refine ⟨(C a).inner_box_inside ht ((show latticeDist _ _ ≤ t/20 from H).trans (by omega)), ?_⟩
    intro y hy
    have h₁ := latticeDist_comm x (translatedReservoirArrayCenter o t a)
    have h₂ : latticeDist (translatedReservoirArrayCenter o t a) y ≤ t :=
      (C a).inside_subset_box hy
    have h₃ := latticeDist_triangle x (translatedReservoirArrayCenter o t a) y
    change latticeDist (translatedReservoirArrayCenter o t a) x ≤ t/20 at H
    omega
  have H := (sum_le_sum (s := Finset.univ) (fun a _ => hArms a)).trans
    (G.sum_armCounts_le_outer_wiredMass G₀ hFin A (fun _ => 3*t) hInt hBdry hOp hAtt hh)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,pow_two,Nat.cast_id] using H

#print axioms outer_wiredMass_ge_of_grid_circuits

end ReservoirGeometry
end KiwiLean.R404.Triangular
