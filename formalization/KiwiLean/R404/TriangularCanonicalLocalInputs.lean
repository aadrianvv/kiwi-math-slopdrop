import KiwiLean.R404.TriangularPositiveCanonicalRecords
import KiwiLean.R404.TriangularCanonicalLocalMass
import KiwiLean.R404.TriangularArmTranslation

/-! Plug the checked §7 marginal estimates into the actual §8–9
canonical-record construction. The assumptions are literal ordinary
crossing and arm estimates; there is no positive atom premise. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular
open RectPivotal

structure CanonicalWindowTests (q b K M c c₁ c₂ c₃ : ℝ) (lmin : ℕ) : Prop where
  shield : ∀ (k : ℕ) {l : ℕ}, lmin ≤ l → ShieldConfinement (k+1) l
  laws : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin ≤ l →
    |(p:ℝ)-1/2| *(l:ℝ) ^ (3/4:ℝ) ≤ 1 →
    (1/4:ℝ) ≤ p.val ∧ (1/4:ℝ) ≤ 1-p.val ∧
    (∀ j : ℤ, q ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event) ∧
    (∀ (i : ShieldOpenIndex), i.1 ≠ 0 → q ≤ (siteLaw p).real (literalShieldBridgeTest l i).event) ∧
    q ≤ (siteLaw p).real (literalRootBridgeTest l).event ∧
    (∀ k j, j ∈ shieldClosedIndices (k+1) →
      q ≤ (siteLaw p).real (literalShieldClosedTest (k+1) l j).event) ∧
    (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ) ∈ betweenCritical p → RectArmPower u l M) ∧
    (∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l →
      (siteLaw p).real (fullPlaneArm y L) ≤ K*(L:ℝ)^(-armExponent)) ∧
    (∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l →
      b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm y L)) ∧
    ∀ C : AnnularCandidate 0 l, FixedCircuitEq15Inputs C p K b c c₁ c₂ c₃

theorem positiveRecordInputs_of_window_tests
    {q b K M c c₁ c₂ c₃ : ℝ} {lmin : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < b) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hc : 0 < c) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (H : CanonicalWindowTests q b K M c c₁ c₂ c₃ lmin) : PositiveRecordInputs := by
  let a := b*2^(-armExponent)
  have ha : 0 < a := by
    exact mul_pos hb (Real.rpow_pos_of_pos (by norm_num) _)
  let B := 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    (reservoirMomentBudgetConstant_pos (by positivity) (by positivity) hK 368).le
  let A := 2*(1+2*B)
  have hA : 0 < A := by dsimp [A]; positivity
  have hChoose : 1+2*B ≤ A/2 := by dsimp [A]; linarith
  obtain ⟨l₁,δ,hδ,HTail⟩ := exists_canonical_marginal_tail hK hb hM A
  obtain ⟨α,hα,D,hD,HF⟩ := exists_canonical_marginal_frequency hK hb hc h₁ h₂ h₃
  let l₀ := max 24000 (max lmin l₁)
  have h₀ : 24000 ≤ l₀ := le_max_left ..
  have h₁' : lmin ≤ l₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂' : l₁ ≤ l₀ := (le_max_right _ _).trans (le_max_right _ _)
  apply positiveRecordInputs_of_canonical_ordinary
  refine ⟨l₀,q,a,K,A,α,D,δ, (by decide : 2000 ≤ (24000:ℕ)).trans h₀,
    hq,hq',ha,hK,hA,hα,hD,hδ,hChoose,?_⟩
  intro k l p hl hNear
  have hl' : 0 < l := (by decide : 0 < (24000:ℕ)).trans_le (h₀.trans hl)
  obtain ⟨hp,hp',hCirc,hBridge,hRoot,hClosed,hRect,hUpper,hLower,hEq⟩ :=
    H.laws p (h₁'.trans hl) hNear
  refine ⟨H.shield k (h₁'.trans hl),hCirc,hBridge,hRoot,hClosed k,?_,?_,?_,?_⟩
  · have Hlower := hLower 0 (2*l) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at Hlower
    simpa only [a,mul_assoc] using Hlower
  · intro r hr hr'
    rw [← origin_fullPlaneArm_eq_radius hr]
    exact hUpper 0 r hr (by omega)
  · exact HTail (h₂'.trans hl) hNear hRect hUpper hLower
  · intro center C seed hs u hu
    exact HF (h₀.trans hl) p hp hp' C hs (hEq C.recenter) u hu

#print axioms positiveRecordInputs_of_window_tests
end KiwiLean.R404.Triangular
