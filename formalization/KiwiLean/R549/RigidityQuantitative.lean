import KiwiLean.R549.RigidityResidual

/-!
# Quantitative rigidity: the summed derivative deficits

The graph deficit inequality retains all boundary-edge mass. Summing it
through one or two generations proves the exact weighted derivative bounds.
This file uses no witness-exposure or equality-classification declaration.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "M" => (Fintype.card V / 2)

/-- The actual root deficit `E` in RIGIDITY.md. -/
noncomputable def rootIndependenceDeficit (d : ℕ) : RatPoly :=
  block d ^ (Fintype.card V / (2 * d)) - residualIndependencePolynomial G ∅

private structure NonnegativeExposure (m : ℕ) (S : Finset V) : Prop where
  independent : G.IsIndepSet (S : Set V)
  slots_eq : slots S = (m : ℤ)
  nonnegative : 0 ≤ surplus G S

omit [DecidableEq V] in
private theorem large_order_ledger {d : ℕ} (positive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (largeOrder : d + 3 ≤ M) :
    2 ∣ Fintype.card V ∧ M = (Fintype.card V / (2 * d)) * d ∧ 2 * d ≤ M := by
  obtain ⟨j, order⟩ := divisible
  have evenOrder : 2 ∣ Fintype.card V := ⟨j * d, by rw [order]; ac_rfl⟩
  have quotient : Fintype.card V / (2 * d) = j := by
    rw [order, Nat.mul_comm (2 * d) j]
    exact Nat.mul_div_cancel _ (by omega)
  have half : M = j * d := by
    rw [order, show 2 * d * j = (j * d) * 2 by ac_rfl]
    exact Nat.mul_div_cancel _ (by decide)
  have twoBlocks : 2 ≤ j := by
    by_contra few
    have choices : j = 0 ∨ j = 1 := by omega
    rcases choices with h | h
    · simp [h] at half
      omega
    · simp [h] at half
      omega
  exact ⟨evenOrder, quotient.symm ▸ half, (Nat.mul_le_mul_right d twoBlocks).trans_eq half.symm⟩

private theorem nonnegative_root (evenOrder : 2 ∣ Fintype.card V) :
    NonnegativeExposure G M ∅ := by
  have rootSlots : slots (∅ : Finset V) = (↑(M : ℕ) : ℤ) := by simp [slots]
  have rootX := (root_surplus G evenOrder).trans rootSlots
  exact ⟨by simp [SimpleGraph.isIndepSet_iff], rootSlots, by rw [rootX]; positivity⟩

private theorem root_deficit_eq_exposure {d : ℕ} (positive : 0 < d)
    (evenOrder : 2 ∣ Fintype.card V) (half : M = (Fintype.card V / (2 * d)) * d) :
    rootIndependenceDeficit G d = residualDeficit G d M ∅ := by
  have rootX : surplus G ∅ = (↑(M : ℕ) : ℤ) :=
    (root_surplus G evenOrder).trans (nonnegative_root G evenOrder).slots_eq
  rw [rootIndependenceDeficit, residualDeficit, rootX, half, envelope_untouched_blocks positive]

private theorem singleton_at_large_order {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (evenOrder : 2 ∣ Fintype.card V)
    (twoDegrees : 2 * d ≤ M) (v : V) :
    NonnegativeExposure G (M - 1) {v} ∧ (↑(M : ℕ) : ℤ) - (d : ℤ) ≤ surplus G {v} := by
  have root := nonnegative_root G evenOrder
  have rootX : surplus G ∅ = (↑(M : ℕ) : ℤ) := (root_surplus G evenOrder).trans root.slots_eq
  have available : v ∈ residual G ∅ := by simp
  obtain ⟨_, slotValue, _⟩ := child_exposure_data G ∅ regular root.independent root.slots_eq
    (by omega) root.nonnegative available
  have coordinate : surplus G {v} = (↑(M : ℕ) : ℤ) - residualDegree G ∅ v := by
    simpa [rootX] using surplus_insert G ∅ available
  have ell : (residualDegree G ∅ v : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast residualDegree_le G ∅ regular v
  have lower : (↑(M : ℕ) : ℤ) - (d : ℤ) ≤ surplus G {v} := by rw [coordinate]; omega
  exact ⟨⟨by simp [SimpleGraph.isIndepSet_iff], by simpa using slotValue, by omega⟩, lower⟩

private theorem pair_at_large_order {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (evenOrder : 2 ∣ Fintype.card V)
    (twoDegrees : 2 * d ≤ M) {v w : V} (available : w ∈ residual G {v}) :
    NonnegativeExposure G (M - 2) (insert w {v}) := by
  obtain ⟨singleton, lower⟩ := singleton_at_large_order G positive regular evenOrder twoDegrees v
  obtain ⟨independent, slotValue, _⟩ := child_exposure_data G {v} regular singleton.independent
    singleton.slots_eq (by omega) singleton.nonnegative available
  refine ⟨independent, by simpa only [Nat.sub_sub] using slotValue, ?_⟩
  have ell : (residualDegree G {v} w : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast residualDegree_le G {v} regular w
  rw [surplus_insert G {v} available]
  omega

/-- Either keep the sum of child deficits, or keep the local gain.
The omitted summand is known to have nonnegative coefficients. -/
private theorem two_exposure_lower_bounds {d m : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (evenOrder : 2 ∣ Fintype.card V) (large : d < m)
    {S : Finset V} (state : NonnegativeExposure G m S) :
    CoeffLE (∑ v ∈ residual G S, residualDeficit G d (m - 1) (insert v S))
      (derivative (residualDeficit G d m S)) ∧
    CoeffLE (residualExcess G d S • jump d (m - 1) 1) (derivative (residualDeficit G d m S)) := by
  have bound := derivative_residualDeficit_exposure G S positive regular state.independent
    evenOrder state.slots_eq large state.nonnegative
  have jumpNonneg : CoeffNonneg (jump d (m - 1) 1) :=
    jump_coeffNonneg (by simpa using (by omega : d ≤ m - 1))
  have gainNonneg : CoeffNonneg (residualExcess G d S • jump d (m - 1) 1) :=
    jumpNonneg.smul (by unfold residualExcess; positivity)
  have childNonneg : ∀ v ∈ residual G S, CoeffNonneg (residualDeficit G d (m - 1) (insert v S)) := by
    intro v hv
    obtain ⟨independent, slotValue, floor⟩ := child_exposure_data G S regular state.independent
      state.slots_eq (by omega) state.nonnegative hv
    exact residualDeficit_nonneg G _ positive regular independent evenOrder slotValue (by omega) floor
  constructor
  · intro t
    have b := bound t
    rw [Polynomial.coeff_add] at b
    exact (le_add_of_nonneg_right (gainNonneg t)).trans b
  · intro t
    have b := bound t
    rw [Polynomial.coeff_add] at b
    have sumNonneg : 0 ≤ (∑ v ∈ residual G S, residualDeficit G d (m - 1) (insert v S)).coeff t := by
      rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_nonneg fun v hv => childNonneg v hv t
    exact (le_add_of_nonneg_left sumNonneg).trans b

private theorem child_deficits_below_root_derivative {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (evenOrder : 2 ∣ Fintype.card V) (large : d < M)
    (half : M = (Fintype.card V / (2 * d)) * d) :
    CoeffLE (∑ v : V, residualDeficit G d (M - 1) {v})
      (derivative (rootIndependenceDeficit G d)) := by
  rw [root_deficit_eq_exposure G positive evenOrder half]
  simpa only [residual_empty, Finset.insert_empty] using
    (two_exposure_lower_bounds G positive regular evenOrder large (nonnegative_root G evenOrder)).1

private theorem sum_scaled_polynomials {I : Type*} (A : Finset I) (f : I → ℕ) (d : ℕ) (p : RatPoly) :
    (∑ i ∈ A, (2 * (f i : ℚ) / d) • p) = (2 * (↑(∑ i ∈ A, f i) : ℚ) / d) • p := by
  ext t
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, Nat.cast_sum]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]

/-- Every singleton's boundary contribution survives two root derivatives.
The raw singleton tally equals three times the number of triangles. -/
theorem root_deficit_second_ge_singleton_boundary_sum {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ M) :
    CoeffLE
      ((2 * (↑(∑ v : V, internalEdgeCount G (boundary G {v})) : ℚ) / d) •
        (u ^ (M - 2) - u ^ (M - 2 - d)))
      (derivative (derivative (rootIndependenceDeficit G d))) := by
  obtain ⟨evenOrder, half, twoDegrees⟩ := large_order_ledger (V := V) positive divisible largeOrder
  have rootBound := child_deficits_below_root_derivative G positive regular evenOrder (by omega) half
  have localGain (v : V) :
      CoeffLE (residualExcess G d {v} • jump d (M - 2) 1)
        (derivative (residualDeficit G d (M - 1) {v})) := by
    have state := (singleton_at_large_order G positive regular evenOrder twoDegrees v).1
    simpa only [Nat.sub_sub] using
      (two_exposure_lower_bounds G positive regular evenOrder (by omega) state).2
  have summed := propagate_derivative_through_sum Finset.univ rootBound (fun v _ => localGain v)
  have factor : (∑ v : V, residualExcess G d {v} • jump d (M - 2) 1) =
      (2 * (↑(∑ v : V, internalEdgeCount G (boundary G {v})) : ℚ) / d) • jump d (M - 2) 1 :=
    sum_scaled_polynomials Finset.univ (fun v => internalEdgeCount G (boundary G {v})) d _
  rw [factor, first_jump_eq_pow_sub (by omega : d ≤ M - 2)] at summed
  exact summed

/-- Every independent ordered pair's boundary contribution survives three
root derivatives. Each summand is counted by the actual two exposures. -/
theorem root_deficit_third_ge_ordered_pair_boundary_sum {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ M) :
    CoeffLE
      ((2 * (↑(∑ v : V, ∑ w ∈ residual G {v}, internalEdgeCount G (boundary G (insert w {v}))) : ℚ)
          / d) • (u ^ (M - 3) - u ^ (M - 3 - d)))
      (derivative (derivative (derivative (rootIndependenceDeficit G d)))) := by
  obtain ⟨evenOrder, half, twoDegrees⟩ := large_order_ledger (V := V) positive divisible largeOrder
  have rootBound := child_deficits_below_root_derivative G positive regular evenOrder (by omega) half
  have rootTwice := propagate_derivative_through_sum Finset.univ rootBound
    (fun _ _ => CoeffLE.refl _)
  have singletonBound (v : V) :
      CoeffLE (∑ w ∈ residual G {v}, residualDeficit G d (M - 2) (insert w {v}))
        (derivative (residualDeficit G d (M - 1) {v})) := by
    have state := (singleton_at_large_order G positive regular evenOrder twoDegrees v).1
    simpa only [Nat.sub_sub] using
      (two_exposure_lower_bounds G positive regular evenOrder (by omega) state).1
  have pairBound (v w : V) (available : w ∈ residual G {v}) :
      CoeffLE (residualExcess G d (insert w {v}) • jump d (M - 3) 1)
        (derivative (residualDeficit G d (M - 2) (insert w {v}))) := by
    have state := pair_at_large_order G positive regular evenOrder twoDegrees available
    simpa only [Nat.sub_sub] using
      (two_exposure_lower_bounds G positive regular evenOrder (by omega) state).2
  have singletonTwice (v : V) :
      CoeffLE (∑ w ∈ residual G {v}, residualExcess G d (insert w {v}) • jump d (M - 3) 1)
        (derivative (derivative (residualDeficit G d (M - 1) {v}))) :=
    propagate_derivative_through_sum (residual G {v}) (singletonBound v) (pairBound v)
  have allPairs := propagate_derivative_through_sum Finset.univ rootTwice (fun v _ => singletonTwice v)
  have factor :
      (∑ v : V, ∑ w ∈ residual G {v}, residualExcess G d (insert w {v}) • jump d (M - 3) 1) =
        (2 * (↑(∑ v : V, ∑ w ∈ residual G {v}, internalEdgeCount G (boundary G (insert w {v}))) : ℚ)
          / d) • jump d (M - 3) 1 := by
    calc
      _ = ∑ v : V,
          (2 * (↑(∑ w ∈ residual G {v}, internalEdgeCount G (boundary G (insert w {v}))) : ℚ) / d) •
            jump d (M - 3) 1 := by
        apply Finset.sum_congr rfl
        intro v _
        exact sum_scaled_polynomials (residual G {v})
          (fun w => internalEdgeCount G (boundary G (insert w {v}))) d _
      _ = _ := sum_scaled_polynomials Finset.univ
        (fun v => ∑ w ∈ residual G {v}, internalEdgeCount G (boundary G (insert w {v}))) d _
  rw [factor, first_jump_eq_pow_sub (by omega : d ≤ M - 3)] at allPairs
  exact allPairs

end KiwiLean.R549
