import KiwiLean.S0007.ElectricalNetwork

/-!
The exact resistance update after adding a unit-conductance edge, including
the uniform loss bound used to force short missing edges at the heavy ends
of an extremal graph. The proof uses reciprocity of grounded voltages and
does not take a matrix inverse or postulate a Sherman–Morrison bound.
-/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (N : Network V)

/-- Insert a unit bond in each direction without changing any other
conductance. Existing bonds are allowed in weighted networks. -/
def addUnit (x y : V) : Network V where
  c i j := N.c i j + Cut.cutDelta x i * Cut.cutDelta y j +
    Cut.cutDelta y i * Cut.cutDelta x j
  nonneg i j := add_nonneg (add_nonneg (N.nonneg _ _)
    (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _)))
    (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _))
  symm i j := by rw [N.symm i j]; ring
  connected A hA hA' := by
    obtain ⟨i, hi, j, hj, hij⟩ := N.connected A hA hA'
    refine ⟨i, hi, j, hj, ?_⟩
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hij
      (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _)))
      (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _))

lemma addUnit_laplacian (x y i : V) (f : V → ℝ) :
    Cut.fullL (addUnit N x y).c f i = Cut.fullL N.c f i +
      (Cut.cutDelta x i - Cut.cutDelta y i) * (f x-f y) := by
  have term (a b : V) : (∑ j, (Cut.cutDelta a i * Cut.cutDelta b j) * (f i-f j)) =
      Cut.cutDelta a i * (f i-f b) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp [Cut.cutDelta, ite_mul]
  change (∑ j, (N.c i j + Cut.cutDelta x i * Cut.cutDelta y j +
    Cut.cutDelta y i * Cut.cutDelta x j) * (f i-f j)) = _
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [term, term]
  unfold Cut.fullL
  by_cases hx : i = x <;> by_cases hy : i = y <;>
    simp_all [Cut.cutDelta]

/-- Bi-terminal drops for the old and new graph. -/
theorem voltage_update (x y i j s t : V) :
    voltage N s t i - voltage N s t j =
      (voltage (addUnit N x y) s t i - voltage (addUnit N x y) s t j) +
      (voltage (addUnit N x y) s t x - voltage (addUnit N x y) s t y) *
      (voltage N x y i - voltage N x y j) := by
  let U := voltage (addUnit N x y) s t
  have he : (∑ z, voltage N i j z * Cut.fullL (addUnit N x y).c U z) =
      voltage N i j s - voltage N i j t := by
    dsimp only [U]
    simp_rw [voltage_laplacian]
    exact sum_injection _ _ _
  simp_rw [addUnit_laplacian, mul_add, Finset.sum_add_distrib] at he
  rw [voltage_pair] at he
  have hs : (∑ z, voltage N i j z * ((Cut.cutDelta x z-Cut.cutDelta y z)*(U x-U y))) =
      (voltage N i j x - voltage N i j y) * (U x-U y) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_injection]
  rw [hs] at he
  rw [reciprocity N s t i j, reciprocity N x y i j]
  change _ = (U i-U j) + (U x-U y)*(voltage N i j x-voltage N i j y)
  linarith only [he]

/-- Sherman–Morrison/electrical single-edge update, proved from unit
current solutions rather than assumed for a resistance matrix. -/
theorem resistance_update (x y i j : V) :
    resistance N i j - resistance (addUnit N x y) i j =
      (voltage N x y i-voltage N x y j)^2 / (1+resistance N x y) := by
  let v := voltage (addUnit N x y) i j x - voltage (addUnit N x y) i j y
  let d := voltage N x y i-voltage N x y j
  have h1 := voltage_update N x y i j i j
  simp only [voltage_ground, sub_zero] at h1
  change resistance N i j = resistance (addUnit N x y) i j + v*d at h1
  have h2 := voltage_update N x y x y i j
  rw [reciprocity N i j x y] at h2
  simp only [voltage_ground, sub_zero] at h2
  change d = v+v*resistance N x y at h2
  have h2' : d = v*(1+resistance N x y) := by linarith only [h2]
  have hpos : 0 < 1+resistance N x y := by linarith [resistance_nonneg N x y]
  apply (eq_div_iff (ne_of_gt hpos)).2
  change _ = d^2
  calc
    _ = (v*d)*(1+resistance N x y) := by rw [h1]; ring
    _ = d*(v*(1+resistance N x y)) := by ring
    _ = d^2 := by rw [← h2']; ring

theorem resistance_loss_bounds (x y i j : V) :
    0 ≤ resistance N i j - resistance (addUnit N x y) i j ∧
    resistance N i j - resistance (addUnit N x y) i j ≤ (resistance N x y)^2 := by
  have hR := resistance_nonneg N x y
  have hpos : 0 < 1+resistance N x y := by linarith
  rw [resistance_update]
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, (div_le_iff₀ hpos).2 ?_⟩
  let d := voltage N x y i-voltage N x y j
  have hc : |d| ≤ resistance N x y := abs_transfer_le N x y i j
  have hlo : 0 ≤ resistance N x y + d := by linarith [(abs_le.mp hc).1]
  have hhi : 0 ≤ resistance N x y - d := sub_nonneg.mpr (abs_le.mp hc).2
  change d^2 ≤ _
  nlinarith only [mul_nonneg hlo hhi, mul_nonneg (sq_nonneg (resistance N x y)) hR]

def degreeMass (i : V) : ℝ := ∑ j, N.c i j

lemma degree_addUnit (x y : V) :
    degreeMass (addUnit N x y) = degreeMass N + pointWeight x + pointWeight y := by
  funext i
  simp [degreeMass, addUnit, Finset.sum_add_distrib, Cut.cutDelta,
    pointWeight]

/-- The manuscript's (3) for the actual network resistances. Only the
ordinary positive-volume proviso remains. -/
theorem true_add_edge_comparison (x y : V) (hvol : 0 < weightMass (degreeMass N)) :
    weightedK (degreeMass (addUnit N x y)) (resistance (addUnit N x y)) -
      weightedK (degreeMass N) (resistance N) ≥
      (fromPoint (degreeMass N) (resistance N) x +
       fromPoint (degreeMass N) (resistance N) y + resistance N x y -
       2 * weightedK (degreeMass N) (resistance N)) / (weightMass (degreeMass N)+2) -
       (weightMass (degreeMass N)+2)/2*(resistance N x y)^2 := by
  rw [degree_addUnit]
  exact add_edge_comparison x y hvol (fun i ↦ Finset.sum_nonneg fun j _ ↦ N.nonneg i j)
    (resistance_symm N) (resistance_self N) (fun i j ↦ (resistance_loss_bounds N x y i j).2)

#print axioms resistance_update
#print axioms true_add_edge_comparison
end KiwiLean.S0007.Electrical
