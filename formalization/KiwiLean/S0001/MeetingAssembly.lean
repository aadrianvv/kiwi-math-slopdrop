import KiwiLean.S0001.MeetingPairCorrelation
import KiwiLean.S0001.CutHeatPairBlock

open scoped BigOperators Matrix
open Matrix MeasureTheory Set
open KiwiLean.S0001.Cut

namespace KiwiLean.S0001

/-- Isolated finite-grid stationary-collision principle: its hypotheses refer
    to the actual Poissonized stochastic kernel, not an arbitrary supplied
    hit probability. It will be discharged by the deterministic grid
    second-moment argument. -/
def StationaryKilledCollision (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
    ∀ (P : X → X → ℝ) (B : Finset X) (w Z : X → ℝ) (C : ℝ → ℝ) (r T : ℝ),
      0 < r → 0 < T → (∀ x z, 0 ≤ P x z) → (∀ x, ∑ z, P x z=1) →
      (∀ x, 0 ≤ w x) → (∑ x,w x=1) → (∀ z,∑ x,w x*P x z=w z) →
      (∀ x,0 ≤ Z x) → (∀ x ∉ B, Z x=0) → (∑ x,w x*Z x=1) →
      Continuous C → (∀ t ≥ 0, 0 ≤ C t) →
      ((∫ t in (0:ℝ)..T, C t) ≤ T/2) →
      (∀ t ≥ 0, ∑ x, w x * (Z x * (KernelCompare.kernel (Matrix.of P) (r*t) *ᵥ Z) x) = 1+C t) →
      (∑ x, w x * (KernelCompare.kernel (UniformizedSemigroup.killedMatrix P B) (r*T) *ᵥ SetSeries.alive B) x) ≤ 1/2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Assembly of the actual independent-chain meeting bound, with only the
    general finite-grid stationary-collision principle isolated as input.
    All matrices, exact continuous-time clocks, probability weights, Green
    inputs, covariance integral and arbitrary-start mixing are provided by
    the checked finite-state definitions and analytic estimates. -/
theorem pair_mean_bound_of_stationary_principle
    (p : ι → ℝ) (a h : ι → ι → ℝ) (m : ι × ι → ℝ) (H : ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i,p i=1) (ha : ∀ i j, 0 ≤ a i j) (hb : balanced a)
    (hH : 0 < H) (h0 : ∀ i j, 0 ≤ h i j) (hh : ∀ i j, h i j ≤ H)
    (hd : ∀ y, dirichlet (symmetricPart a) p (h y) y)
    (hm : pairDirichlet p a m) (hPrinciple : StationaryKilledCollision (ι×ι)) :
    ∀ x, m x ≤ 20*H := by
  obtain ⟨r, hr, _, hcap⟩ := pair_clock_exists p a hp ha
  let P := pairUniform p a r
  let B : Finset (ι × ι) := PairHitting.diagonal
  let w := pairMass p
  let Z := pairCollision p
  let C := gramExcess (orthLap p a)
  obtain ⟨hp0, hprow, hpstat⟩ := pairUniform_stochastic p a hp ha hb r hr hcap
  obtain ⟨hCcont,hC0,hCint,hCbound⟩ := weighted_gramExcess_bound p a h H hp hs ha hb hH h0 hh hd
  have hCinterval : (∫ t in (0:ℝ)..H, C t) ≤ H/2 := by
    rw [intervalIntegral.integral_of_le hH.le]
    apply le_trans _ hCbound
    apply setIntegral_mono_set hCint
    · exact Filter.Eventually.of_forall hC0
    · exact Filter.Eventually.of_forall fun x hx => hx.1
  have hZ0 : ∀ x, 0 ≤ Z x := by
    intro x
    unfold Z pairCollision collisionWeight
    split
    · exact div_nonneg zero_le_one (hp x.1).le
    · exact le_rfl
  have hZoff : ∀ x ∉ B, Z x = 0 := by
    intro x hx
    have hne : x.1 ≠ x.2 := fun he => hx ((PairHitting.mem_diagonal x).2 he)
    simp [Z,pairCollision,collisionWeight,hne]
  have hZmass : ∑ x, w x * Z x = 1 := pair_collision_mass p hp hs
  have hcor : ∀ t ≥ 0,
      ∑ x, w x * (Z x * (KernelCompare.kernel (Matrix.of P) (r*t) *ᵥ Z) x) = 1+C t := by
    intro t ht
    rw [pair_uniformized_kernel p a hp r hr t, ← pair_collision_correlation p a hp t]
    apply Finset.sum_congr rfl
    intro x hx
    unfold Matrix.mulVec dotProduct
    simp only [w,Z]
    ring
  have hstation := hPrinciple P B w Z C r H hr hH hp0 hprow
    (fun x => (pairMass_pos p hp x).le) (pairMass_sum p hs) hpstat hZ0 hZoff hZmass
    hCcont (fun t _ => hC0 t) hCinterval hcor
  exact pair_mean_le_of_mix_success p a m hp ha hb hs hm r hr hcap H hH
    (fun x => (weighted_heat_tv_bound_unconditional p a h H x hp hs ha hb hH h0 hh hd).le)
    hstation

end KiwiLean.S0001
