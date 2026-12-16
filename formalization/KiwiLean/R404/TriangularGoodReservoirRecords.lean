import KiwiLean.R404.TriangularConditionalPatchBudget
import KiwiLean.R404.TriangularReservoirRecordMarkov

/-! R404 §8, (16)–(18): no probability or first/fourth moments of a
good exterior record are assumed once the outermost-circuit partition
and the ordinary local site estimates have been supplied. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404

namespace ReservoirPartition

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {S : Set Ω} {V : Ω → ℕ∞} (R : ReservoirPartition μ S V ι)

private def exteriorObservable (ω : Ω) : ℕ :=
  ∑ i, (R.record i).indicator (fun _ => R.exteriorMass i) ω

private def hiddenObservable {k : ℕ} (e : ∀ i, Fin k ≃ Fin (R.count i)) (j : Fin k) (ω : Ω) : ℕ :=
  ∑ i, (R.record i).indicator (R.hiddenMass i (e i j)) ω

private theorem exteriorObservable_measurable : Measurable R.exteriorObservable :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (R.measurable_record i)

private theorem hiddenObservable_measurable {k : ℕ}
    (e : ∀ i, Fin k ≃ Fin (R.count i)) (j : Fin k) : Measurable (R.hiddenObservable e j) :=
  Finset.measurable_sum _ fun i _ =>
    (R.measurable_hidden i (e i j)).indicator (R.measurable_record i)

private theorem exteriorObservable_eq {i : ι} {ω : Ω} (h : ω ∈ R.record i) :
    R.exteriorObservable ω = R.exteriorMass i := by
  unfold exteriorObservable
  rw [Finset.sum_eq_single i, indicator_of_mem h]
  · intro j _ hj
    exact indicator_of_notMem (Set.disjoint_left.mp (R.disjoint_record hj.symm) h) _
  · simp

private theorem hiddenObservable_eq {k : ℕ} (e : ∀ i, Fin k ≃ Fin (R.count i))
    (j : Fin k) {i : ι} {ω : Ω} (h : ω ∈ R.record i) :
    R.hiddenObservable e j ω = R.hiddenMass i (e i j) ω := by
  unfold hiddenObservable
  rw [Finset.sum_eq_single i,indicator_of_mem h]
  · intro z _ hz
    exact indicator_of_notMem (Set.disjoint_left.mp (R.disjoint_record hz.symm) h) _
  · simp

end ReservoirPartition

namespace Triangular

namespace PatchSkeleton

variable {ι κ J : Type*} [Fintype J] (D : PatchSkeleton ι κ)

/-- Conditional Markov is applied to the unmodified independent
exterior-record partition, not after conditioning a second time on
hidden mass. All geometry not supplied by the ordinary bounds is
the checkable outermost-record/cover and the literal bounded-overlap
estimates for the two patch tests. -/
theorem good_reservoir_records_of_ordinary_patch_inputs
    (p : Set.Icc (0:ℝ) 1) (F : Finset ι) (G : Finset κ)
    {k l m d : ℕ} (hk : 0 < k) (hl : 2000 ≤ l) (hnum : F.card+G.card ≤ m*k)
    {q a K : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (ho : ∀ i ∈ F, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G, q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real D.rootJoin.event)
    (hReach : (D.skeleton F G).event ⊆ fullPlaneArm 0 (l/1000))
    (hArm : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent))
    (hDropA : (F \ D.retainOpen F (reservoirAnchorPatchTestSites l)).card+
      (G \ D.retainClosed G (reservoirAnchorPatchTestSites l)).card ≤ d)
    (hDropR : ∀ j ∈ remoteReservoirPatchIndices k l,
      (F \ D.retainOpen F (reservoirRemotePatchTestSites l j)).card+
        (G \ D.retainClosed G (reservoirRemotePatchTestSites l j)).card ≤ d)
    {S : Set Config} (R : ReservoirPartition (siteLaw p) S clusterVolume J)
    (hCover : (⋃ i, R.record i) = (D.skeleton F G).event) (e : ∀ i, Fin k ≃ Fin (R.count i))
    (hW : ∀ (i : J) ω, ω ∈ R.record i →
      R.exteriorMass i ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard)
    (hX : ∀ (i : J) (j : Fin k) ω, ω ∈ R.record i →
      R.hiddenMass i (e i j) ω ≤
        (originCluster ω ∩ boxAround (positivityReservoirCenter l (j.val+1)) l).ncard) :
    ∃ I : Finset J,
      (a*(q^m)^k/2)*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (R.record i) ∧
      ∀ i ∈ I, siteLaw p (R.record i) ≠ 0 ∧
        R.recordMomentScore ((l:ℝ)^volumeExponent) i ≤ 2*(reservoirMomentBudgetConstant q a K d*k) := by
  let μ := siteLaw p
  let E := (D.skeleton F G).event
  let W := R.exteriorObservable
  let X := R.hiddenObservable e
  have hmE : MeasurableSet E := (D.skeleton F G).reads.measurableSet
  have hCover' : (⋃ i, R.record i) = E := hCover
  have hWE : ∀ ω ∈ E, W ω ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard := by
    intro ω hω
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ((congrArg (fun s : Set Config => ω ∈ s) hCover').mpr hω)
    exact (R.exteriorObservable_eq hi).trans_le (hW i ω hi)
  have hXE (j : Fin k) : ∀ ω ∈ E, X j ω ≤
      (originCluster ω ∩ boxAround (positivityReservoirCenter l (j.val+1)) l).ncard := by
    intro ω hω
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ((congrArg (fun s : Set Config => ω ∈ s) hCover').mpr hω)
    exact (R.hiddenObservable_eq e j hi).trans_le (hX i j ω hi)
  obtain ⟨h16,h17⟩ := D.conditional_reservoir_patch_budget p F G hk hl hnum hq hq' ha hK ho hc
    hRoot hReach hArm hDropA hDropR W X R.exteriorObservable_measurable
    (R.hiddenObservable_measurable e) hWE hXE
  have hWI : IntegrableOn (fun ω => (W ω:ℝ)) E μ := by
    simpa only [IntegrableOn,pow_one] using integrable_cast_pow_of_ae_le
      (ν := μ.restrict E) R.exteriorObservable_measurable
      (N := (reservoirShieldRectangle k l).ncard)
      (ae_restrict_of_forall_mem hmE fun ω hω => (hWE ω hω).trans
        (Set.ncard_le_ncard inter_subset_right (reservoirShieldRectangle_finite k l))) 1
  have hXI (j : Fin k) : IntegrableOn (fun ω => (X j ω:ℝ)^4) E μ :=
    integrable_cast_pow_of_ae_le (ν := μ.restrict E) (R.hiddenObservable_measurable e j)
      (N := (boxAround (positivityReservoirCenter l (j.val+1)) l).ncard)
      (ae_restrict_of_forall_mem hmE fun ω hω => (hXE j ω hω).trans
        (Set.ncard_le_ncard inter_subset_right (finite_boxAround _ _))) 4
  have hL : 0 < (l:ℝ)^volumeExponent := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hB : 0 < reservoirMomentBudgetConstant q a K d * (k:ℝ) :=
    mul_pos (reservoirMomentBudgetConstant_pos hq ha hK d) (Nat.cast_pos.mpr hk)
  obtain ⟨I,hMass,hGood⟩ := R.goodMomentRecords_of_conditional_budget hCover e W X hL hB hWI hXI
    (fun _ _ h => R.exteriorObservable_eq h) (fun _ j _ h => R.hiddenObservable_eq e j h) h17
  refine ⟨I,?_,hGood⟩
  calc
    _ = (a*(q^m)^k*(l:ℝ)^(-armExponent))/2 := by ring
    _ ≤ μ.real E/2 := div_le_div_of_nonneg_right h16 (by norm_num)
    _ ≤ _ := hMass

end PatchSkeleton

#print axioms PatchSkeleton.good_reservoir_records_of_ordinary_patch_inputs

end Triangular

end KiwiLean.R404

