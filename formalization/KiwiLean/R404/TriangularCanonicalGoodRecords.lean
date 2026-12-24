import KiwiLean.R404.TriangularCanonicalShieldEvents
import KiwiLean.R404.TriangularGoodReservoirRecords

/-! R404 §8, (16)–(18) for the actual canonical conjunction of
finite cylinder events. Ordinary event probabilities and the
outermost-circuit exterior record geometry remain explicit. -/

noncomputable section

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def canonicalShieldEvent (k l : ℕ) : Set Config :=
  ((literalShieldRootTest l).event ∩
    ⋂ i ∈ shieldOpenIndices k, (literalShieldOpenTest l i).event) ∩
      ⋂ j ∈ shieldClosedIndices k, (literalShieldClosedTest k l j).event

theorem canonicalShieldEvent_eq_skeleton {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (((canonicalLiteralShieldTests k l).skeleton hk hl).skeleton
      (shieldOpenIndices k) (shieldClosedIndices k)).event = canonicalShieldEvent k l := by
  let T := canonicalLiteralShieldTests k l
  let D := T.skeleton hk hl
  change ((literalShieldRootTest l).event ∩
      ⋂ i ∈ shieldOpenIndices k, (D.opened i).event) ∩
      (⋂ j ∈ shieldClosedIndices k, (D.closed j).event) = _
  have ho : (⋂ i ∈ shieldOpenIndices k, (D.opened i).event) =
      ⋂ i ∈ shieldOpenIndices k, (literalShieldOpenTest l i).event := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h i hi
      have H := h i hi
      rw [T.skeleton_opened_eq hk hl hi] at H
      exact H
    · intro h i hi
      rw [T.skeleton_opened_eq hk hl hi]
      exact h i hi
  have hc : (⋂ j ∈ shieldClosedIndices k, (D.closed j).event) =
      ⋂ j ∈ shieldClosedIndices k, (literalShieldClosedTest k l j).event := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h j hj
      have H := h j hj
      rw [T.skeleton_closed_eq hk hl hj] at H
      exact H
    · intro h j hj
      rw [T.skeleton_closed_eq hk hl hj]
      exact h j hj
  rw [ho,hc,canonicalShieldEvent]

theorem canonicalShieldEvent_implies_zeroArm {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    canonicalShieldEvent k l ⊆ fullPlaneArm 0 (l/1000) :=
  canonicalShieldEvent_eq_skeleton hk hl ▸ literalShield_implies_zeroArm hk hl

/-- Literal quantitative good-record selection. No bounded overlap,
one-arm reachability, patch moment, or good-record probability is
assumed: these now follow from the literal event and ordinary inputs. -/
theorem good_records_of_canonical_shield {J : Type*} [Fintype J]
    (p : Set.Icc (0:ℝ) 1) {k l : ℕ} (hk : 0 < k) (hl : 2000 ≤ l)
    {q a K : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (ho : ∀ i ∈ shieldOpenIndices k, q ≤ (siteLaw p).real (literalShieldOpenTest l i).event)
    (hc : ∀ j ∈ shieldClosedIndices k, q ≤ (siteLaw p).real (literalShieldClosedTest k l j).event)
    (hRoot : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real (literalShieldRootTest l).event)
    (hArm : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent))
    {S : Set Config} (R : ReservoirPartition (siteLaw p) S clusterVolume J)
    (hCover : (⋃ i, R.record i) = canonicalShieldEvent k l)
    (e : ∀ i, Fin k ≃ Fin (R.count i))
    (hW : ∀ (i : J) ω, ω ∈ R.record i →
      R.exteriorMass i ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard)
    (hX : ∀ (i : J) (j : Fin k) ω, ω ∈ R.record i →
      R.hiddenMass i (e i j) ω ≤
        (originCluster ω ∩ boxAround (positivityReservoirCenter l (j.val+1)) l).ncard) :
    ∃ I : Finset J,
      (a*(q^40)^k/2)*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (R.record i) ∧
      ∀ i ∈ I, siteLaw p (R.record i) ≠ 0 ∧
        R.recordMomentScore ((l:ℝ)^volumeExponent) i ≤ 2*(reservoirMomentBudgetConstant q a K 368*k) := by
  let T := canonicalLiteralShieldTests k l
  have hl' : 0 < l := by omega
  let D := T.skeleton hk hl'
  have H := T.skeleton_drop_bounds hk hl'
  have ho' : ∀ i ∈ shieldOpenIndices k, q ≤ (siteLaw p).real (D.opened i).event := by
    intro i hi
    rw [T.skeleton_opened_eq hk hl' hi]
    exact ho i hi
  have hc' : ∀ j ∈ shieldClosedIndices k, q ≤ (siteLaw p).real (D.closed j).event := by
    intro j hj
    rw [T.skeleton_closed_eq hk hl' hj]
    exact hc j hj
  exact D.good_reservoir_records_of_ordinary_patch_inputs p (shieldOpenIndices k) (shieldClosedIndices k)
    (m := 40) (d := 368) hk hl (shieldRequirements_card_le hk) hq hq' ha hK ho' hc'
    hRoot (literalShield_implies_zeroArm hk hl') hArm H.1 (fun j _ => H.2 j)
    R (hCover.trans (canonicalShieldEvent_eq_skeleton hk hl').symm) e hW hX

#print axioms good_records_of_canonical_shield

end KiwiLean.R404.Triangular

