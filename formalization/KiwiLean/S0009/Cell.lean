import KiwiLean.S0009.GridTime
import KiwiLean.S0009.Stable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact occupation of the lattice path extended as a step function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma cell_cover {n : ℕ} (p : 0 < n) {t : ℝ} (h : t ∈ Ico (0:ℝ) 1) :
    ∃ i < n, t ∈ cell n i := by
  have P : 0 < (n:ℝ) := by positivity
  have D : 0 ≤ t*n := mul_nonneg h.1 P.le
  let i := ⌊t*n⌋₊
  refine ⟨i,?_,(div_le_iff₀ P).mpr (Nat.floor_le D),
    (lt_div_iff₀ P).mpr (Nat.lt_floor_add_one _)⟩
  exact Nat.floor_lt D |>.mpr ((mul_lt_mul_of_pos_right h.2 P).trans_eq (one_mul _))

lemma cell_unit {n i : ℕ} (p : 0 < n) (h : i < n) : cell n i ⊆ Ico (0:ℝ) 1 := by
  intro t ht
  exact ⟨le_trans (by positivity) ht.1,ht.2.trans_le
    ((div_le_one (by positivity)).mpr (by exact_mod_cast h))⟩

lemma cell_exclusive {n i j : ℕ} (p : 0 < n) {t : ℝ}
    (a : t ∈ cell n i) (b : t ∈ cell n j) : i = j := by
  have D : 0 < (n:ℝ) := by positivity
  have E := (div_lt_div_iff_of_pos_right D).mp (a.1.trans_lt b.2)
  have F := (div_lt_div_iff_of_pos_right D).mp (b.1.trans_lt a.2)
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast E))
    (Nat.le_of_lt_succ (by exact_mod_cast F))

def cellIn (w : Path) (n : ℕ) (Z : Finset ℤ) (i : ℕ) :=
  if position w i ∈ Z then cell n i else ∅

def spent (w : Path) (n : ℕ) (Z : Finset ℤ) :=
  ⋃ i ∈ Finset.range n, cellIn w n Z i

lemma in_cell {w : Path} {n i : ℕ} {Z : Finset ℤ} {t : ℝ} :
    t ∈ cellIn w n Z i ↔ position w i ∈ Z ∧ t ∈ cell n i := by
  unfold cellIn
  split <;> simp_all

lemma in_spent {w : Path} {n : ℕ} {Z : Finset ℤ} {t : ℝ} :
    t ∈ spent w n Z ↔ ∃ i < n, position w i ∈ Z ∧ t ∈ cell n i := by
  simp only [spent,mem_iUnion,Finset.mem_range,in_cell,exists_prop]

lemma spent_finite (w : Path) {n : ℕ} (p : 0 < n) (Z : Finset ℤ) :
    volume (spent w n Z) ≠ ⊤ := by
  have E : spent w n Z ⊆ Ico (0:ℝ) 1 := by
    intro t ht
    obtain ⟨i,h,_,q⟩ := in_spent.mp ht
    exact cell_unit p h q
  exact ne_of_lt ((measure_mono E).trans_lt (by simp [Real.volume_Ico]))

lemma cell_cost (w : Path) {n : ℕ} (p : 0 < n) (Z : Finset ℤ) (i : ℕ) :
    volume.real (cellIn w n Z i) = (∑ z ∈ Z, if position w i = z then (1:ℝ) else 0)/n := by
  rw [Finset.sum_ite_eq,cellIn]
  split
  · rw [cell,Real.volume_real_Ico_of_le
      ((div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mpr (by linarith))]
    ring
  simp

lemma spent_cost (w : Path) {n : ℕ} (p : 0 < n) (Z : Finset ℤ) :
    volume.real (spent w n Z) = (∑ z ∈ Z, (gridCount w n z : ℝ))/n := by
  have E : Set.PairwiseDisjoint (↑(Finset.range n)) (cellIn w n Z) := by
    intro i _ j _ e
    exact disjoint_left.mpr fun _ a b => e (cell_exclusive p (in_cell.mp a).2 (in_cell.mp b).2)
  have H (i : ℕ) : MeasurableSet (cellIn w n Z i) := by
    unfold cellIn cell
    split <;> simp [measurableSet_Ico]
  have F (i : ℕ) : volume (cellIn w n Z i) ≠ ⊤ := by
    unfold cellIn cell
    split <;> simp [Real.volume_Ico]
  rw [spent,measureReal_biUnion_finset E (fun i _ => H i) (fun i _ => F i)]
  simp_rw [cell_cost w p Z]
  rw [←Finset.sum_div,Finset.sum_comm]
  simp [gridCount]

end KiwiLean.S0009
