import KiwiLean.S0003.BoundaryMean
import KiwiLean.S0003.StableWindow
import KiwiLean.S0003.NoHit

/-! A finite mesh sandwich with a boundary charge. Arbitrarily
distant competitors are permitted. Offset cutoff stability means
that the boundary charge stays fixed as the test set grows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable {ι κ : Type*} [LinearOrder ι] [Fintype κ]
    (u : Finset ι) (z : ι → Coord d) {Q P : Set (Coord d)}
    {B : κ → Set (Coord d)}
    (c : ∀ x, Continuous (fun t => F t x))
    {β : ℝ} (bp : 0 ≤ β) {T : ℝ} (p : 0 < T)
    (b : ∀ θ, ∀ x ∈ Q, |F θ x| ≤ T) (h : ∀ i ∈ u, z i ∈ Q)

include c bp p b h

lemma mesh_upper (g : ∀ i ∈ u, (↑(before u z i) : Set (Coord d)) ⊆ P) :
    u.card * noHit ν F β P ≤ expectedCells ν F β T Q := by
  have H := finite_anchor ν F u z c β p (fun i hi θ => b θ _ (h i hi))
  have L : z '' (↑u : Set ι) ⊆ Q := by
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  refine le_trans ?_ (expected_mono ν F c bp p L)
  rw [H,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => noHit_le ν F c bp (g i hi)

theorem mesh_lower (e : u.Nonempty)
    (g : ∀ i ∈ u, ∀ y ∈ P, z i + y ∈ Q → y ∈ before u z i)
    (a : ∀ j, ∀ θ, ∀ x ∈ B j, |F θ x| ≤ T)
    (w : ∀ C : Set (Coord d), Convex ℝ C → ∀ x ∈ C, x ∈ Q → ∀ y ∈ C, y ∉ Q →
      ∃ j, (B j ∩ C).Nonempty) :
    expectedCells ν F β T (z '' (↑u : Set ι)) ≤
      (∑ j, expectedCells ν F β T (B j)) + u.card * noHit ν F β P := by
  have U : (0:ℝ) < u.card := by exact_mod_cast Finset.card_pos.mpr e
  rw [←sub_le_iff_le_add',mul_comm,←div_le_iff₀ U]
  apply le_noHit
  intro Z hz
  rw [div_le_iff₀ U,mul_comm (pattern _ _ _ _ _),sub_le_iff_le_add']
  obtain ⟨R,q,k⟩ := finite_bound F c (cluster (∅ ∪ Z))
  have r : 0 < T+R := by positivity
  have L (i : ι) (hi : i ∈ u) (θ : Θ) (y : Coord d) (hy : y ∈ cluster (∅ ∪ Z)) :
      |F θ (z i + y)| ≤ T+R := by
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (b θ _ (h i hi)) (k θ y hy))
  have K := expected_boundary ν F u z c h
    (fun i hi y hy => g i hi y (hz hy)) w bp r L
  have V (X : Set (Coord d)) (m : ∀ θ, ∀ x ∈ X, |F θ x| ≤ T) :
      expectedCells ν F β (T+R) X = expectedCells ν F β T X :=
    expected_stable ν F c bp r p
      (fun θ x hx => (m θ x hx).trans (le_add_of_nonneg_right q.le)) m
  have A (j : κ) := V _ (a j)
  have D : ∀ θ, ∀ x ∈ z '' (↑u : Set ι), |F θ x| ≤ T := by
    rintro θ _ ⟨i,hi,rfl⟩
    exact b θ _ (h i hi)
  simp_rw [A,V _ D] at K
  exact K

end Arrangement
end KiwiLean.S0003
