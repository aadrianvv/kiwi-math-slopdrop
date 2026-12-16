import KiwiLean.R404.TriangularCanonicalShieldSelection
import KiwiLean.R404.TriangularOrdinaryShieldRoot

/-! R404 §8, (16)–(18) applied to the canonical finite exterior
partition. The size of an actual outside contribution and each
ordinary wired count are dominated by the literal geometric covers. -/

noncomputable section

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem canonicalShieldPartition_exteriorMass_le (p : Set.Icc (0:ℝ) 1) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hConfine : ShieldConfinement k l)
    (q : CanonicalShieldCode hk hl hConfine) {ω : Config}
    (h : ω ∈ (canonicalShieldPartition p hk hl hConfine).record q) :
    (canonicalShieldPartition p hk hl hConfine).exteriorMass q ≤
      (originCluster ω ∩ reservoirShieldRectangle k l).ncard := by
  let X := canonicalShieldSelection hk hl hConfine
  have hRec : ω ∈ X.record q.val := h
  have hE := (selectCanonicalShieldMode_spec (X.select_of_mem hRec)).1
  change X.exteriorMass q.val ≤ _
  unfold BoundedReservoirSelection.exteriorMass
  rw [← X.localReach_of_record hRec]
  apply Set.ncard_le_ncard _ ((reservoirShieldRectangle_finite k l).subset Set.inter_subset_right)
  intro x hx
  have hx' : Walk ((q.val.1.layout hl).exteriorSites ω) 0 x := hx
  have hO := mem_originCluster_iff_walk.mpr (hx'.mono Set.inter_subset_left)
  exact ⟨hO,hConfine ω hE hO⟩

theorem canonicalShieldPartition_hiddenMass_le (p : Set.Icc (0:ℝ) 1) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hConfine : ShieldConfinement k l)
    (q : CanonicalShieldCode hk hl hConfine) (j : Fin k) {ω : Config}
    (h : ω ∈ (canonicalShieldPartition p hk hl hConfine).record q) :
    (canonicalShieldPartition p hk hl hConfine).hiddenMass q (canonicalShieldIndex p q j) ω ≤
      (originCluster ω ∩ boxAround (positivityReservoirCenter l (j.val+1)) l).ncard := by
  let X := canonicalShieldSelection hk hl hConfine
  let G := q.val.1.layout hl
  have hRec : ω ∈ X.record q.val := h
  obtain ⟨hE,hSel⟩ := selectCanonicalShieldMode_spec (X.select_of_mem hRec)
  have ha : G.Attached ω j :=
    q.val.1.allAttached_of_shieldEvent hSel hk hl (canonicalShieldEnvelope k l) hE j
  have hOp : G.BoundariesOpen ω := q.val.1.boundariesOpen_of_selected hSel hl
  have hIndex : X.activeIndex q.val (canonicalShieldIndex p q j) = j :=
    canonicalShieldIndex_activeIndex p q j
  change X.hiddenMass q.val (canonicalShieldIndex p q j) ω ≤ _
  unfold BoundedReservoirSelection.hiddenMass BoundedReservoirSelection.allHiddenMass
  rw [hIndex]
  apply Set.ncard_le_ncard _ ((finite_boxAround _ _).subset Set.inter_subset_right)
  intro x hx
  have hx' : x ∈ G.wiredCluster j (G.restrictBits ω j) := hx
  constructor
  · rw [G.originCluster_eq_glued hOp]
    exact .inr (Set.mem_iUnion.mpr ⟨j,by rwa [ite_eq_left ha]⟩)
  · have H := (q.val.1 j).inside_subset_box hx'.1
    change x ∈ boxAround (shieldCenter l ((j.val:ℤ)+1)) l at H
    simpa only [shieldCenter,positivityReservoirCenter,Nat.cast_add,Nat.cast_one] using H

/-- Entire §8 quantitative output from ordinary arm/circuit/rectangle
probabilities and confinement by the prescribed outer closed shield.
The actual outermost exterior partition, good-record mass, and
conditional budget are proved rather than supplied. -/
theorem canonicalShield_good_record_mass_of_ordinary_inputs
    (p : Set.Icc (0:ℝ) 1) {k l : ℕ} (hk : 0 < k) (hl : 2000 ≤ l)
    (hConfine : ShieldConfinement k l)
    {q a K : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (hCirc : ∀ j : ℤ, q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event)
    (hBridge : ∀ (i : ShieldOpenIndex), i.1 ≠ 0 → q ≤ (siteLaw p).real (literalShieldBridgeTest l i).event)
    (hRootBridge : q ≤ (siteLaw p).real (literalRootBridgeTest l).event)
    (hClosed : ∀ j ∈ shieldClosedIndices k, q ≤ (siteLaw p).real (literalShieldClosedTest k l j).event)
    (hArmLower : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 (2*l)))
    (hArmUpper : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent)) :
    let R := canonicalShieldPartition p hk (show 0 < l by omega) hConfine
    ∃ I : Finset (CanonicalShieldCode hk (show 0 < l by omega) hConfine),
      ((a*q^3)*((q^3)^40)^k/2)*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (R.record i) ∧
      ∀ i ∈ I, siteLaw p (R.record i) ≠ 0 ∧
        R.recordMomentScore ((l:ℝ)^volumeExponent) i ≤
          2*(reservoirMomentBudgetConstant (q^3) (a*q^3) K 368*k) := by
  have hl' : 0 < l := by omega
  let R := canonicalShieldPartition p hk hl' hConfine
  have h₀ : q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest 0 l).event := by
    have H : shieldCenter l 0 = (0:Site) := by
      change ((8:ℤ)*0*(l:ℤ), (0:ℤ)) = ((0:ℤ),(0:ℤ))
      simp
    simpa only [H] using hCirc 0
  have hq₃ : q^3 ≤ q := by
    nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hq'),mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq')]
  exact good_records_of_canonical_shield p hk hl (by positivity : 0 < q^3) (hq₃.trans hq')
    (by positivity : 0 < a*q^3) hK
    (fun i _ => literalShieldOpenTest_lower_of_ordinary_crossings p (by omega) hq.le hq' hCirc hBridge i)
    (fun j hj => hq₃.trans (hClosed j hj))
    (literalShieldRootTest_lower_of_ordinary_tests p (by omega) hq.le ha.le hArmLower h₀ (hCirc 1) hRootBridge)
    hArmUpper R (canonicalShieldPartition_event p hk hl' hConfine)
    (canonicalShieldIndex p) (fun i _ hi => canonicalShieldPartition_exteriorMass_le p hk hl' hConfine i hi)
    (fun i j _ hi => canonicalShieldPartition_hiddenMass_le p hk hl' hConfine i j hi)

#print axioms canonicalShield_good_record_mass_of_ordinary_inputs

end KiwiLean.R404.Triangular

