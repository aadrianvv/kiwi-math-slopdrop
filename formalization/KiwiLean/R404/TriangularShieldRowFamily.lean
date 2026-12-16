import KiwiLean.R404.TriangularCanonicalShieldRow
import KiwiLean.R404.TriangularEventuallyGoodRows
import KiwiLean.R404.TriangularOrdinaryRowScale

/-! Uniform ordinary percolation inputs give eventual actual record rows.
The same fixed moment constant works for arbitrarily many reservoirs. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

def CanonicalShieldOrdinaryData (lmin : ℕ) (q a K A α D : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) {l : ℕ} (p : Set.Icc (0:ℝ) 1),
      lmin ≤ l → |(p:ℝ)-1/2| *(l:ℝ) ^ (3/4:ℝ) ≤ 1 →
      ShieldConfinement (k+1) l ∧
      (∀ j : ℤ, q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event) ∧
      (∀ (i : ShieldOpenIndex), i.1 ≠ 0 → q ≤ (siteLaw p).real (literalShieldBridgeTest l i).event) ∧
      q ≤ (siteLaw p).real (literalRootBridgeTest l).event ∧
      (∀ j ∈ shieldClosedIndices (k+1), q ≤ (siteLaw p).real (literalShieldClosedTest (k+1) l j).event) ∧
      a*(l:ℝ) ^ (-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 (2*l)) ∧
      (∀ r : ℕ, 0 < r → r ≤ l →
        (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ) ^ (-armExponent)) ∧
      (∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        δ ≤ siteLaw p {ω | 4*A*(l:ℝ)^volumeExponent ≤ (C.recenter.fixedInteriorCount seed ω:ℝ)}) ∧
      (∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        ∀ u, |u| ≤ Real.pi*(l:ℝ)^volumeExponent →
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            1-α*min (u^2) 1 ∧
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            recordDecay α D u)

theorem eventualOrdinaryRecords_of_canonical_shields
    (x : ℝ) (lmin : ℕ) (hlmin : 2000 ≤ lmin) {q a K A α D : ℝ} {δ : ℝ≥0∞}
    (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (hA : 0 < A) (hα : 0 < α) (hD : 1 ≤ D)
    (hChoose : 1+2*(2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368) ≤ A/2)
    (data : CanonicalShieldOrdinaryData lmin q a K A α D δ) :
    ∀ᶠ k : ℕ in atTop, EventualOrdinaryRecords (x := x) (A := A)
      (B := 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368) (a := α) (D := D) δ k := by
  let B := 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    (reservoirMomentBudgetConstant_pos (by positivity) (by positivity) hK 368).le
  filter_upwards [eventually_ordinaryRow_scale x A B hA hB hChoose] with k hk
  let s := (A*((k:ℝ)+1)) ^ (1/volumeExponent)
  obtain ⟨hs,hScale⟩ := hk
  let c := ((a*q^3)*((q^3)^40) ^ (k+1)/2)
  refine ⟨s,c,hs,by dsimp [c]; positivity,?_⟩
  filter_upwards [hScale,(reservoirFloor_tendsto_atTop hs).eventually_ge_atTop lmin] with R H hl
  let l := ⌊R/s⌋₊
  let p := nearCriticalProbability x R
  let n := ⌊R^volumeExponent⌋₊
  let L := (l:ℝ)^volumeExponent
  obtain ⟨hL,hπ,hNear,hEnd,hStart⟩ := H
  obtain ⟨hConf,hCirc,hBridge,hRoot,hClosed,hLower,hUpper,hTail,hFreq⟩ := data k p hl hNear
  have hl' : 0 < l := (by decide : 0 < 2000).trans_le (hlmin.trans hl)
  let Q := canonicalShieldPartition p (Nat.succ_pos k) hl' hConf
  obtain ⟨I,hMass,hEach⟩ := canonicalShield_good_record_mass_of_ordinary_inputs p
    (Nat.succ_pos k) (hlmin.trans hl) hConf hq hq' ha hK hCirc hBridge hRoot hClosed hLower hUpper
  have hI : I.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hMass
    exact (not_le_of_gt (show 0 < c*(l:ℝ) ^ (-armExponent) by
      dsimp [c]; have : 0 < (l:ℝ) := by exact_mod_cast hl'
      positivity)) hMass
  refine ⟨_,_,Q,I,hI,hMass,?_⟩
  intro i hi
  obtain ⟨hpos,hScore⟩ := hEach i hi
  have hScore' : Q.recordMomentScore L i ≤ B*((k:ℝ)+1) := by
    simpa only [B,L,Nat.cast_succ,mul_assoc] using hScore
  let ξ := canonicalShieldOrdinaryRow p hl' hConf i n hpos hD hα hπ hScore' hStart hEnd hTail hFreq
  exact ⟨hpos,ξ.exterior_le,ξ,canonicalShieldIndex p i,rfl,rfl,rfl,fun _ => rfl⟩

#print axioms eventualOrdinaryRecords_of_canonical_shields
end KiwiLean.R404.Triangular
