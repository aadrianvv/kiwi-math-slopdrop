import KiwiLean.S0009.Witness
import KiwiLean.S0009.IndependentTail

/-! Splitting at a deterministic time. We keep the filtration on
the canonical space and state independence for arbitrary future tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def coordinate (i : ℕ) (w : Path) := w i

lemma coordinate_meas (i : ℕ) : Measurable (coordinate i) := measurable_pi_apply _

lemma witness_congr {n : ℕ} {w v : Path} (h : ∀ i < n, w i = v i) (x : ℝ) :
    w ∈ Witness n x ↔ v ∈ Witness n x := by
  have E (i : ℕ) (p : i ≤ n) : position w i = position v i := by
    apply Finset.sum_congr rfl
    exact fun j hj => h j ((Finset.mem_range.mp hj).trans_le p)
  have V : visits w n = visits v n := by
    funext j
    apply Finset.sum_congr rfl
    intro i hi
    rw [E i (by simpa using hi)]
  simp only [Witness,mem_ofPred_eq,Ahead,V,E n le_rfl]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => by rw [E _ hi]

lemma witness_past (n : ℕ) (x : ℝ) :
    MeasurableSet[observed coordinate (Iio n)] (Witness n x) := by
  let _ : MeasurableSpace Path := observed coordinate (Iio n)
  let Y (w : Path) (i : ℕ) := if i < n then w i else 0
  have H := witness_meas n x
  have e : Witness n x = Y ⁻¹' Witness n x := Set.ext fun w =>
    witness_congr (fun i hi => by simp [Y,hi]) _
  rw [e]
  apply H.preimage
  apply Measurable.of_eval
  intro i
  by_cases q : i < n
  · simp only [Y,ite_eq_left q]
    exact observed_meas (X := coordinate) (s := Iio n) (i := i) q
  simp only [Y,ite_eq_right q]
  exact measurable_const

lemma shift_future {B : Set Path} (h : MeasurableSet B) (n : ℕ) :
    MeasurableSet[observed coordinate (Ici n)] {w | shift w n ∈ B} := by
  let _ : MeasurableSpace Path := observed coordinate (Ici n)
  apply h.preimage
  apply Measurable.of_eval
  intro i
  exact observed_meas (X := coordinate) (s := Ici n) (i := n+i) (Nat.le_add_right _ _)

lemma witness_indep {μ : Measure Path} [IsProbabilityMeasure μ] (ind : iIndepFun coordinate μ)
    (n : ℕ) (x : ℝ) {B : Set Path} (h : MeasurableSet B) :
    μ.real (Witness n x ∩ {w | shift w n ∈ B}) =
      μ.real (Witness n x)*μ.real {w | shift w n ∈ B} := by
  have sep : Disjoint (Iio n) (Ici n) := disjoint_left.mpr fun _ l r => (show _ < n from l).not_ge r
  have H := (observed_indep coordinate_meas ind sep).indepSet_of_measurableSet
    (witness_past n x) (shift_future h n)
  have E := (indepSet_iff_measure_inter_eq_mul (witness_meas n x)
    (observed_le coordinate_meas _ _ (shift_future h n)) μ).mp H
  exact (congrArg ENNReal.toReal E).trans ENNReal.toReal_mul

end KiwiLean.S0009
