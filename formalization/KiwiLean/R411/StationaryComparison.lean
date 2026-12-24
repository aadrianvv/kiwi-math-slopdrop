import KiwiLean.R411.CentralParameters
import KiwiLean.R411.NearGrid

/-! # Excluding stationary competitors using the common test

In the two ranges below, no coarse Shadrin bound is needed. The test
is chosen before the polynomial nodes, the competitor, and the point.
The assumptions for the near region use the interpolation identity on
a neighborhood, while at and after the first node its value suffices.
-/

noncomputable section
namespace KiwiLean.R411
open NearLarge

def cutoffTime (n k : ℕ) :=
  if n-k ≤ 49 then scale n k * cutoff n k else NearMiddle.t₀ n k

/-- Node data shared by the two regions. -/
structure RootData (n k : ℕ) (u : Fin (n-k-1) → ℝ) (i : Fin (n-k-1)) : Prop where
  pos : ∀ j, 0 < u j
  upper : ∀ j, u j ≤ 2*scale n k
  first : ∀ j, j ≠ i → u i < u j
  mean : ∑ j, u j = ((n-k-1:ℕ):ℝ)*scale n k
  equation : ∀ x, Central.Equation u k (scale n k) (Central.speed n k) x

theorem stationary_comparison {n k : ℕ} (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
    ∀ (u : Fin (n-k-1) → ℝ) (i : Fin (n-k-1)), RootData n k u i →
    ∀ (Y : ℝ → ℝ) (t : ℝ), 0 < t → t ≤ scale n k → HasDerivAt Y 0 t →
      (t < u i → cutoffTime n k ≤ t ∧
        Nonempty (Nodes.Interpolation u k (scale n k) (n-k:ℕ) t Y)) →
      (u i ≤ t → Central.Interpolates u k (scale n k) (n-k:ℕ) t (Y t)) →
      |Y t| < endpointRatio n k f := by
  obtain ⟨f,hf,beats⟩ := order_comparison (n := n) (k := k) (by omega) (by omega) (Or.inr range)
  refine ⟨f,hf,?_⟩
  intro u i grid Y t tp tb stationary before after
  rw [BeatsInterior,ite_eq_right (by omega : ¬(n ≤ 16 ∨ k ≤ 37))] at beats
  rcases lt_or_ge t (u i) with ht|ht
  · obtain ⟨low,expansion⟩ := before ht
    have least (j : Fin (n-k-1)) : u i ≤ u j := by
      by_cases h : j = i
      · exact le_of_eq (congrArg u h.symm)
      · exact (grid.first j h).le
    have data : Nodes.NearData n k u i Y t :=
      ⟨tp,ht,least,grid.upper,grid.mean,grid.equation 0,stationary,expansion⟩
    by_cases h : n-k ≤ 49
    · rw [ite_eq_left h] at beats
      rw [cutoffTime,ite_eq_left h] at low
      exact (data.large (by omega) low).trans_lt (beats.2 _ (low.trans_lt ht))
    · rw [ite_eq_right h] at beats
      rw [cutoffTime,ite_eq_right h] at low
      exact (data.middle (by omega) low).trans_lt (beats.2 _ (low.trans_lt ht))
  have central := Central.central_grid (n := n) (k := k) (by omega) (by omega)
    grid.pos grid.upper i grid.first grid.equation ⟨ht,tb⟩ (after ht)
  apply central.trans_lt
  split at beats
  · have h := beats.1
    rwa [ite_eq_right (by omega : ¬ n-k ≤ 25)] at h
  · exact beats.1

#print axioms stationary_comparison
end KiwiLean.R411
