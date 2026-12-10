import KiwiLean.Wave3_7Realization
import KiwiLean.Wave3_7Degree
import KiwiLean.Wave3_7Segment

/-! Wave 3.7. Every tuple of positive integers followed by 1 occurs as the
minimal period sequence of the Ehrhart coefficients of a full-dimensional
convex rational polytope. The ambient space is ℝ^n and counting uses ℤ^n. -/
namespace KiwiLean.Wave3_7
open Finset Set
noncomputable section

/-- McAllister–Rochais period-sequence question. For any positive dimension n
and positive prescribed entries p₀,...,pₙ₋₁, one full-dimensional convex
rational polytope has those exact minimal periods and a positive constant
leading coefficient. All coefficients are defined on ℤ, and the lattice-count
identity holds for every positive integer dilation. -/
theorem every_period_sequence (n : ℕ) (hn : 0<n) (p : ℕ → ℕ) (hp : ∀ j<n, 0<p j) :
    ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ (interior K).Nonempty ∧
      HasPeriodSequence K n p := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact realize_period_sequence_dimension_one p (hp 0 (by decide))
    | succ d =>
      have hcard : Fintype.card (HostAxis d) = d+2 := by simp [HostAxis,Nat.add_comm]
      obtain ⟨K,Q,F,hK,hcv,hi,he,hr⟩ := geometric_period_polynomial d p (fun j hj => hp j (by omega))
      let e : HostAxis d ≃ Fin (d+2) := Fintype.equivOfCardEq (by simpa using hcard)
      let P := coordImage e K
      have rat : IsRationalPolytope P := coordImage_rational e hK
      have cv : Convex ℝ P := by
        intro x hx y hy s t hs ht hst
        exact hcv hx hy hs ht hst
      have ho : (interior P).Nonempty := by
        obtain ⟨x,hx⟩ := hi
        have gOpen : IsOpen (coordImage e (interior K)) :=
          isOpen_interior.preimage (continuous_pi (fun j => continuous_apply (e j)))
        have gsub : coordImage e (interior K) ⊆ P := fun _ h => (interior_subset (s := K) h)
        refine ⟨fun j => x (e.symm j),interior_maximal gsub gOpen ?_⟩
        change (fun j => x (e.symm (e j))) ∈ interior K
        simpa using hx
      have count (k : ℕ) (hk : 0<k) : ((dilatedLattice k P).ncard:ℚ) =
          Q.eval (k:ℚ)+∑ j ∈ range (d+2), (k:ℚ)^j*F j k := by
        dsimp only [P]; rw [coordImage_count]; exact he k hk
      obtain ⟨hd,hc⟩ := leading_degree_of_periodic_count P rat ho (by simp) Q F p
        (fun j hj => by
          simp only [Fintype.card_fin] at hj
          exact ⟨hp j hj,(hr j (by omega) _).mpr (dvd_refl _)⟩)
        (by simpa only [Fintype.card_fin] using count)
      refine ⟨P,cv,rat,ho,period_sequence_of_count P _ p Q F (fun j hj => hr j (by omega))
        count (by simpa using hd) (by simpa using hc)⟩

#print axioms every_period_sequence
end
end KiwiLean.Wave3_7
