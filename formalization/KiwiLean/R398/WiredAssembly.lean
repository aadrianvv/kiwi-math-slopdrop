import KiwiLean.R398.WiredRough
import KiwiLean.R398.WiredDiameter

/-! Assemble the wired comparison from the remaining independent inputs.
Ordinary disk LSW and local RSW now account for both rough bounds; the
conditional comparison itself is not used in their proof. -/

namespace KiwiLean.R398.Arm

open Filter Real Set
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

/-- Macroscopic clearance, e.g. from Koebe, for every comparable domain. -/
def MacroscopicClearance (ρ : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ U : Set Site, Domain U → R/3 ≤ radius U → radius U ≤ 3*R →
    disk (ρ*R) ⊆ U

/-- The uniform positive mesoscopic expectation from §7. -/
def MesoscopicPower (h : ℝ → ℝ) (k γ β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ U : Set Site,
    Domain U → R/3 ≤ radius U → radius U ≤ 3*R →
      |testMass h U (meso γ R)/(k*(meso γ R)^armExponent)-1| ≤ K*R^(-β)

/-- Fast coupling through a common outermost circuit, in the form
consumed by the verified finite conditional comparison. -/
def CommonCircuitPower (γ β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ U V : Set Site, Domain U → Domain V →
    radius U = R → R/3 ≤ radius V → radius V ≤ 3*R →
      ∃ pair : CircuitPair U V (meso γ R), pair.error ≤ K*R^(-β)

theorem wiredPower_of_local_inputs {p ρ k γ btest bpair : ℝ} {h : ℝ → ℝ}
    (hrs : AttachmentRSW p) (hLSW : DiskArmPower) (hρ : 0 < ρ)
    (clear : MacroscopicClearance ρ) (win : Window h) (hk : 0 < k)
    (hγ : 0 < γ) (hγ' : γ < 1) (ht : 0 < btest) (hp : 0 < bpair)
    (tests : MesoscopicPower h k γ btest) (pairs : CommonCircuitPower γ bpair) :
    WiredPower (min btest (bpair/2)) := by
  let η := min btest (bpair/2)
  have he : 0 < η := lt_min ht (by positivity)
  have het : η ≤ btest := min_le_left _ _
  have hep : 2*η ≤ bpair := by have := min_le_right btest (bpair/2); linarith
  obtain ⟨Kt,hKt,htst⟩ := tests
  obtain ⟨Kp,hKp,hpair⟩ := pairs
  obtain ⟨Kr,hKr,hrou⟩ := hrs.rough_of_diskArmPower hLSW hρ hγ hγ' he
  let K := max Kr (max Kt Kp)
  have hK : 1 ≤ K := hKr.trans (le_max_left _ _)
  have hK₁ : Kt ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : Kp ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK₃ : Kr ≤ K := le_max_left _ _
  have hev : ∀ᶠ R : ℝ in atTop, ∀ U V : Set Site, Domain U → Domain V →
      radius U = R → R/3 ≤ radius V → radius V ≤ 3*R →
      WiredAt h k K (meso γ R) (R^(-η)) U V := by
    filter_upwards [clear,htst,hpair,hrou,eventually_meso_clearance hρ hγ,
      eventually_ge_atTop (1:ℝ)] with R hc ht' hp' hr hmeso hR U V hu hv heq hlo hhi
    let ℓ := meso γ R
    have hL : 1 ≤ ℓ := Real.one_le_rpow hR (by linarith)
    have hRR : 0 < R := zero_lt_one.trans_le hR
    have huL : R/3 ≤ radius U := by linarith
    have huH : radius U ≤ 3*R := by linarith
    have cu := hc U hu huL huH
    have cv := hc V hv hlo hhi
    have hInn {S : Set Site} (hS : disk (ρ*R) ⊆ S) : inner ℓ ⊆ S := by
      intro x hx
      apply hS
      have hh : euclideanRadius x ≤ 50*ℓ+1 := hx
      change euclideanRadius x ≤ ρ*R
      change 1604*ℓ ≤ ρ*R at hmeso
      linarith
    have hbTest : Kt*R^(-btest) ≤ K*R^(-η) :=
      mul_le_mul hK₁ (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg het))
        (Real.rpow_nonneg hRR.le _) (by linarith)
    have hbPair : Kp*R^(-bpair) ≤ K*(R^(-η))^2 := by
      rw [← Real.rpow_mul_natCast hRR.le,show -η*(↑(2:ℕ):ℝ) = -(2*η) by push_cast; ring]
      exact mul_le_mul hK₂ (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hep))
        (Real.rpow_nonneg hRR.le _) (by linarith)
    obtain ⟨pair,hpB⟩ := hp' U V hu hv heq hlo hhi
    obtain ⟨attach,rough⟩ := hr hv hlo hhi cv
    refine ⟨hL,hInn cu,hInn cv,⟨pair,hpB.trans hbPair⟩,
      (ht' U hu huL huH).trans hbTest,(ht' V hv hlo hhi).trans hbTest,?_,?_⟩
    · exact attach.trans (mul_le_mul_of_nonneg_right hK₃ (condArm_pos hv hL).le)
    · exact rough.trans (mul_le_mul_of_nonneg_right hK₃ (by positivity))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hev
  refine ⟨h,k,γ,K,R₀,win,hk,hγ,hγ',hK,?_⟩
  intro U V hu hv hbig hlo hhi
  exact hR₀ (radius U) hbig U V hu hv rfl hlo hhi

end
/-- Existence statement expected from the mesoscopic transform proof. -/
def MesoscopicTests : Prop :=
  ∃ (h : ℝ → ℝ) (k γ η₁ K R₀ : ℝ), Window h ∧ 0 < k ∧ 0 < γ ∧ γ < 1 ∧
    0 < η₁ ∧ 0 < K ∧ ∀ (R : ℝ) (U : Set Site), R₀ ≤ R → Domain U →
      R/3 ≤ radius U → radius U ≤ 3*R →
        |testMass h U (meso γ R)/(k*(meso γ R)^armExponent)-1| ≤ K*R^(-η₁)

theorem wiredPower_of_mesoscopicTests {p ρ : ℝ}
    (hrs : AttachmentRSW p) (hLSW : DiskArmPower) (hρ : 0 < ρ)
    (clear : MacroscopicClearance ρ) (test : MesoscopicTests)
    (pairs : ∀ γ ∈ Ioo (0:ℝ) 1, ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β) :
    ∃ η : ℝ, 0 < η ∧ WiredPower η := by
  obtain ⟨h,k,γ,η₁,K,R₀,hw,hk,hγ,hγ',hη,hK,ht⟩ := test
  obtain ⟨β,hβ,hpairs⟩ := pairs γ ⟨hγ,hγ'⟩
  have ht' : MesoscopicPower h k γ η₁ :=
    ⟨K,hK,(eventually_ge_atTop R₀).mono fun R hR U hu hlo hhi => ht R U hR hu hlo hhi⟩
  exact ⟨min η₁ (β/2),lt_min hη (by positivity),
    wiredPower_of_local_inputs hrs hLSW hρ clear hw hk hγ hγ' hη hβ ht' hpairs⟩

end KiwiLean.R398.Arm
