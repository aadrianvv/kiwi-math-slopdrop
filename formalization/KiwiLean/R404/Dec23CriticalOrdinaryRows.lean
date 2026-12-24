import KiwiLean.R404.TriangularShieldRowFamily
import KiwiLean.R398.ArmDomain
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory
namespace KiwiLean.R404.Triangular.RecordCross
open KiwiLean.R398.Arm

theorem nearCritical_zero_eq_critical (R:ℝ):nearCriticalProbability 0 R=critical:=by
  apply Subtype.ext
  norm_num [nearCriticalProbability,critical]

def CriticalOrdinaryData (lmin : ℕ) (q a K A α D : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) {l : ℕ}  ,
      lmin ≤ l →
      ShieldConfinement (k+1) l ∧
      (∀ j : ℤ, q ≤ (siteLaw critical).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event) ∧
      (∀ (i : ShieldOpenIndex), i.1 ≠ 0 → q ≤ (siteLaw critical).real (literalShieldBridgeTest l i).event) ∧
      q ≤ (siteLaw critical).real (literalRootBridgeTest l).event ∧
      (∀ j ∈ shieldClosedIndices (k+1), q ≤ (siteLaw critical).real (literalShieldClosedTest (k+1) l j).event) ∧
      a*(l:ℝ) ^ (-armExponent) ≤ (siteLaw critical).real (fullPlaneArm 0 (2*l)) ∧
      (∀ r : ℕ, 0 < r → r ≤ l →
        (siteLaw critical).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ) ^ (-armExponent)) ∧
      (∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        δ ≤ siteLaw critical {ω | 4*A*(l:ℝ)^volumeExponent ≤ (C.recenter.fixedInteriorCount seed ω:ℝ)}) ∧
      (∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        ∀ u, |u| ≤ Real.pi*(l:ℝ)^volumeExponent →
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw critical‖ ≤
            1-α*min (u^2) 1 ∧
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw critical‖ ≤
            recordDecay α D u)

theorem critical_eventual_ordinary_records
    (lmin : ℕ) (hlmin : 2000 ≤ lmin) {q a K A α D : ℝ} {δ : ℝ≥0∞}
    (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (hA : 0 < A) (hα : 0 < α) (hD : 1 ≤ D)
    (hChoose : 1+2*(2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368) ≤ A/2)
    (data : CriticalOrdinaryData lmin q a K A α D δ) :
    ∀ᶠ k : ℕ in atTop, EventualOrdinaryRecords (x := 0) (A := A)
      (B := 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368) (a := α) (D := D) δ k := by
  let B := 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    (reservoirMomentBudgetConstant_pos (by positivity) (by positivity) hK 368).le
  filter_upwards [eventually_ordinaryRow_scale 0 A B hA hB hChoose] with k hk
  let s := (A*((k:ℝ)+1)) ^ (1/volumeExponent)
  obtain ⟨hs,hScale⟩ := hk
  let c := ((a*q^3)*((q^3)^40) ^ (k+1)/2)
  refine ⟨s,c,hs,by dsimp [c]; positivity,?_⟩
  filter_upwards [hScale,(reservoirFloor_tendsto_atTop hs).eventually_ge_atTop lmin] with R H hl
  let l := ⌊R/s⌋₊
  let p := nearCriticalProbability 0 R
  let n := ⌊R^volumeExponent⌋₊
  let L := (l:ℝ)^volumeExponent
  obtain ⟨hL,hπ,_hNear,hEnd,hStart⟩ := H
  have pc : p=critical:=nearCritical_zero_eq_critical R
  have Hdata:=data k hl
  rw [←pc] at Hdata
  obtain ⟨hConf,hCirc,hBridge,hRoot,hClosed,hLower,hUpper,hTail,hFreq⟩ := Hdata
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


#print axioms critical_eventual_ordinary_records
end KiwiLean.R404.Triangular.RecordCross
end
