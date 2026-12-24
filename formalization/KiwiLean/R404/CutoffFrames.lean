import KiwiLean.R404.CutoffCritical
import KiwiLean.R404.SnapshotTests

/-! # Finite frames for the separated critical tests -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def touch (S : Finset Index) (t : ℝ) (i : ℕ) :=
  S.biUnion fun j => around (mesh_pos i) (pad t j)

theorem touch_count (S : Finset Index) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ((touch S t i).card:ℝ) ≤ C*(meshRadius i)^2 := by
  choose K pos bound using fun j => quad_mesh_count (pad t j)
  refine ⟨1+∑ j ∈ S, K j,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (pos j).le),?_⟩
  intro i
  have one : 1 ≤ meshRadius i := by unfold meshRadius;linarith [Nat.cast_nonneg (α:=ℝ) i]
  have count : (touch S t i).card ≤ ∑ j ∈ S, (around (mesh_pos i) (pad t j)).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ ∑ j ∈ S, ((around (mesh_pos i) (pad t j)).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ j ∈ S, K j*(meshRadius i)^2 := Finset.sum_le_sum fun j _ =>
      bound j (mesh_pos i) one
    _ ≤ _ := by rw [← Finset.sum_mul,add_mul];exact le_add_of_nonneg_left (by positivity)

theorem touch_reads (S : Finset Index) (t : ℝ) (i : ℕ) (a b : Config)
    (same : EqOn a b (touch S t i)) : a ∈ simultaneous S t i ↔ b ∈ simultaneous S t i := by
  apply forall₂_congr
  intro j hj
  apply GPSQuad.tile_reads (pad t j)
  intro x hx
  exact same (Finset.mem_biUnion.mpr ⟨j,hj,by
    simpa only [around,Set.Finite.mem_toFinset] using hx⟩)

theorem test_preimage (S : Finset Index) (t : ℝ) (i : ℕ) :
    simultaneous S t i = encode (meshRadius i) (mesh_pos i) ⁻¹' allTests S t := rfl

def statistic (e η : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) : ℝ≥0∞ :=
  let R := meshRadius i
  ENNReal.ofReal (criticalSum (touch S t i) ⌊η*R⌋₊ (microRadius e R) (fire R)
    (simultaneous S t i))

def actual (e : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) : ℝ≥0∞ :=
  (law selected e i : Measure State) (allTests S t)

theorem sandwich (e η : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) :
    statistic e η S t i ≤ actual e S t i ∧
    actual e S t i ≤ statistic e η S t i + markLaw (badPair (touch S t i) (meshRadius i) e η) := by
  have me : MeasurableSet (simultaneous S t i) := by
    rw [test_preimage]
    exact (continuous_encode _ _).measurable (closed S t).measurableSet
  obtain ⟨left,right⟩ := cost_bracket _ e η i me (touch_reads S t i)
  let E := state selected e i ⁻¹' allTests S t
  have eq : actual e S t i = markLaw E := by
    change markLaw.map (state selected e i) (allTests S t) = _
    rw [Measure.map_apply (measurable_state selected_meas _ _) (closed _ _).measurableSet]
  have same : ENNReal.ofReal (markLaw.real E) = actual e S t i :=
    (ENNReal.ofReal_toReal (measure_ne_top markLaw E)).trans eq.symm
  exact ⟨(ENNReal.ofReal_le_ofReal left).trans_eq same,
    same.symm.le.trans ((ENNReal.ofReal_le_ofReal right).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl ENNReal.ofReal_toReal_le)))⟩

#print axioms sandwich
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
