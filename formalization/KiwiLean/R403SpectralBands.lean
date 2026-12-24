import KiwiLean.R403PacketSeeds
import KiwiLean.R403TwistedSpectrum
import KiwiLean.R403SpectralRules

/-!
# R403 Part II: actual spectral bands for the Parseval construction

All shifted Borel cuts lift into the packet commutant. Taking an increasing
family of closed balls produces the finite-measure vacuum columns needed
as seeds. Only the atom at zero and the underlying translation laws enter.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace.PacketSystem

variable {E L F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {W : PacketSystem L F H}
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H} {t : L →L[ℝ] E}
    {Y : E → EndSec L H}

/-- Any lifted spectral cut satisfying the indicated fibre law belongs to
the packet algebra. The twisted generators need not be self-adjoint. -/
theorem shifted_mem (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (ht : HasMoments P T) (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hc : ∀ i y, Commute (W.X i) (Y y) ∧ Commute (star (W.X i)) (Y y))
    {B : Set E} (hb : MeasurableSet B) {Q : EndSec L H}
    (hQ : Acts Q (fun s ↦ P (frequencyShift t B s))) :
    IsStarProjection Q ∧ Q ∈ W.alg := by
  have hproj := hQ.projection (fun s ↦ hp _ (hb.preimage (by fun_prop)))
  refine ⟨hproj, projection_mem hproj.isSelfAdjoint (fun _ _ h ↦ hQ.commute_scalar h) ?_⟩
  intro i
  exact commute_shifted (ht.spectral hp) (fun _ h ↦ (hp _ h).isSelfAdjoint)
    ht t hb hQ hy (fun y ↦ (hc i y).1) (fun y ↦ (hc i y).2)

theorem shifted_exists (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (ht : HasMoments P T) (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hc : ∀ i y, Commute (W.X i) (Y y) ∧ Commute (star (W.X i)) (Y y))
    {B : Set E} (hb : MeasurableSet B) :
    ∃ Q : EndSec L H, Acts Q (fun s ↦ P (frequencyShift t B s)) ∧
      IsStarProjection Q ∧ Q ∈ W.alg := by
  have hg : MeasurableSet {z : L × E | z.2 ∈ frequencyShift t B z.1} :=
    hb.preimage (show Continuous (fun z : L × E ↦ t z.1 + z.2) by fun_prop).measurable
  obtain ⟨Q,hQ⟩ := lift_projections (Q := fun s ↦ P (frequencyShift t B s))
    (fun s ↦ hp _ (hb.preimage (by fun_prop)))
    ((ht.spectral hp).measurable_column (fun _ h ↦ (hp _ h).isSelfAdjoint) hg)
  exact ⟨Q,hQ,shifted_mem hp ht hy hc hb hQ⟩

/-- The vacuum atom gives a bounded family of packet columns. -/
theorem spectral_bands (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (ht : HasMoments P T) (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hc : ∀ i y, Commute (W.X i) (Y y) ∧ Commute (star (W.X i)) (Y y))
    (hi : ∀ x, ‖t x‖ = ‖x‖) {j : F →L[ℂ] H} (ha : P {0} (j W.v) = j W.v) :
    Nonempty (W.Bands j) := by
  let d (n : ℕ) := Metric.closedBall (0 : L) (n : ℝ)
  let B (n : ℕ) := Metric.closedBall (0 : E) (n : ℝ)
  have hm (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  choose Q hQ hQ' using fun n ↦ shifted_exists hp ht hy hc (hm n)
  refine ⟨{
    d := d
    measurable := fun _ ↦ measurableSet_closedBall
    finite := fun _ ↦ (measure_closedBall_lt_top).ne
    cover := ?_
    Q := Q
    q := fun n s ↦ P (frequencyShift t (B n) s)
    act := hQ
    norm_le := fun n ↦ operator_norm_le_one (hQ' n).1
    mem := fun n ↦ (hQ' n).2
    vacuum := ?_ }⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  · intro n x
    have hz : (0 : E) ∈ frequencyShift t (B n) x ↔ x ∈ d n := by
      simp only [frequencyShift, mem_preimage, B, d, add_zero, Metric.mem_closedBall,
        dist_zero_right, hi]
    have hm' : MeasurableSet (frequencyShift t (B n) x) := (hm n).preimage (by fun_prop)
    by_cases h : x ∈ d n
    · rw [indicator_of_mem h]
      have he := (ht.spectral hp).inter hm' (measurableSet_singleton (0:E)) (j W.v)
      rw [ha, inter_eq_right.mpr (singleton_subset_iff.mpr (hz.mpr h)), ha] at he
      exact he
    · rw [indicator_of_notMem h]
      have he := ht.disjoint hp hm' (measurableSet_singleton (0:E))
        (disjoint_singleton_right.mpr (hz.not.mpr h)) (j W.v)
      rwa [ha] at he

#print axioms shifted_exists
#print axioms spectral_bands
end KiwiLean.R403.Trace.PacketSystem
