import KiwiLean.S0001.CutGreen
import KiwiLean.S0007.WeightedComparisons

/-!
Canonical electrical resistance for a finite connected conductance network.
The potential of a unit current from `s` to `t` is grounded at `t` and is
constructed by inverting the killed Laplacian.  In particular, resistance
and reciprocity are not assumptions on an abstract matrix.
-/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

/-- Symmetric nonnegative conductances and connected support. -/
structure Network (V : Type*) [Fintype V] [DecidableEq V] where
  c : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ c i j
  symm : ∀ i j, c i j = c j i
  connected : Poisson.cutIrreducible c

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (N : Network V)

def voltage (s t : V) : V → ℝ := Classical.choose
  (Poisson.exists_unique_dirichlet N.c (Cut.cutDelta s) t N.nonneg N.connected
    (Cut.cutDelta_nonneg s)).exists

lemma voltage_spec (s t : V) :
    (∀ i, 0 ≤ voltage N s t i) ∧ voltage N s t t = 0 ∧
      ∀ i ≠ t, Cut.fullL N.c (voltage N s t) i = Cut.cutDelta s i :=
  Classical.choose_spec (Poisson.exists_unique_dirichlet N.c (Cut.cutDelta s) t
    N.nonneg N.connected (Cut.cutDelta_nonneg s)).exists

def resistance (s t : V) : ℝ := voltage N s t s

lemma balanced : Cut.balanced N.c := fun i ↦
  Finset.sum_congr rfl fun j _ ↦ N.symm i j

@[simp] lemma voltage_ground (s t : V) : voltage N s t t = 0 :=
  (voltage_spec N s t).2.1

@[simp] lemma resistance_self (s : V) : resistance N s s = 0 :=
  voltage_ground N s s

lemma resistance_nonneg (s t : V) : 0 ≤ resistance N s t :=
  (voltage_spec N s t).1 s

/-- The equilibrium equation holds even at the ground, by conservation. -/
lemma voltage_laplacian (s t i : V) :
    Cut.fullL N.c (voltage N s t) i = Cut.cutDelta s i - Cut.cutDelta t i := by
  have hoff (j : V) (hj : j ≠ t) :
      Cut.fullL N.c (voltage N s t) j = Cut.cutDelta s j - Cut.cutDelta t j := by
    simpa [Cut.cutDelta, hj] using (voltage_spec N s t).2.2 j hj
  by_cases hi : i = t
  · subst i
    have hz := Cut.fullL_sum_zero N.c (balanced N) (voltage N s t)
    have hz' : (∑ j, (Cut.cutDelta s j - Cut.cutDelta t j)) = 0 := by
      simp [Finset.sum_sub_distrib, Cut.cutDelta]
    rw [← Finset.sum_erase_add univ _ (mem_univ t)] at hz hz'
    have hsub :
        (∑ j ∈ univ.erase t, Cut.fullL N.c (voltage N s t) j) =
        ∑ j ∈ univ.erase t, (Cut.cutDelta s j-Cut.cutDelta t j) :=
      Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)
    linarith
  · exact hoff i hi

lemma sum_injection (f : V → ℝ) (s t : V) :
    (∑ i, f i * (Cut.cutDelta s i - Cut.cutDelta t i)) = f s-f t := by
  simp [mul_sub, Finset.sum_sub_distrib, Cut.cutDelta, mul_ite]

lemma voltage_pair (f : V → ℝ) (s t : V) :
    (∑ i, voltage N s t i * Cut.fullL N.c f i) = f s - f t := by
  rw [Cut.fullL_symm_pair N.c N.symm]
  simp_rw [voltage_laplacian]
  exact sum_injection f s t

/-- Reciprocity of the transfer impedance, including coincident terminals. -/
lemma reciprocity (s t i j : V) :
    voltage N s t i-voltage N s t j = voltage N i j s-voltage N i j t := by
  have h := voltage_pair N (voltage N s t) i j
  simp_rw [voltage_laplacian] at h
  rw [sum_injection] at h
  exact h.symm

lemma resistance_symm (s t : V) : resistance N s t = resistance N t s := by
  have h := reciprocity N s t t s
  simpa [resistance] using congrArg Neg.neg h

/-- The maximum principle: the source is where the potential is highest. -/
lemma voltage_le_resistance (s t i : V) : voltage N s t i ≤ resistance N s t := by
  let f := fun j ↦ resistance N s t - voltage N s t j
  have hL (j : V) : Cut.fullL N.c f j = -Cut.fullL N.c (voltage N s t) j := by
    unfold Cut.fullL
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f]
    ring
  have h0 := Poisson.nonnegative_of_killed_nonnegative N.c s f N.nonneg N.connected
    (by
      intro j
      rw [Poisson.killed_apply]
      by_cases hj : j = s
      · subst j
        simp [f, resistance]
      · simp only [hj, ite_false]
        change 0 ≤ Cut.fullL N.c f j
        rw [hL, voltage_laplacian]
        simpa [Cut.cutDelta, hj] using Cut.cutDelta_nonneg t j) i
  exact sub_nonneg.mp h0

/-- No interior voltage drop exceeds the source-to-ground drop. -/
lemma abs_transfer_le (s t i j : V) :
    |voltage N s t i - voltage N s t j| ≤ resistance N s t := by
  have hi := voltage_le_resistance N s t i
  have hj := voltage_le_resistance N s t j
  have h := (voltage_spec N s t).1
  exact abs_le.mpr ⟨by linarith [h i], by linarith [h j]⟩

end KiwiLean.S0007.Electrical
