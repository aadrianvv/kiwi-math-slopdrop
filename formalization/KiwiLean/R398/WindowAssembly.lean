import KiwiLean.R398.WiredRoughWindow

/-! Final reduction without an independent one-arm exponent input:
the same verified smoothed window handles the rough mass estimate
inside the comparison, using the local black shield and white circuit
attachment. -/

namespace KiwiLean.R398.Arm

open Filter Real Set
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

theorem wiredPower_of_window_and_circuit {p q k γ btest bpair : ℝ}
    (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    (hk : 0 < k) (hγ : 0 < γ) (hγ' : γ < 1) (ht : 0 < btest) (hp : 0 < bpair)
    (tests : MesoscopicPower Transform.window k γ btest) (pairs : CommonCircuitPower γ bpair) :
    WiredPower (min btest (bpair/2)) := by
  let η := min btest (bpair/2)
  have he : 0 < η := lt_min ht (by positivity)
  have het : η ≤ btest := min_le_left _ _
  have hep : 2*η ≤ bpair := by have := min_le_right btest (bpair/2); linarith
  obtain ⟨Kr,hKr,hrou⟩ := rough_of_window_power hrs hwide hk hγ hγ' ht he tests
  obtain ⟨Kt,hKt,htst⟩ := tests
  obtain ⟨Kp,hKp,hpair⟩ := pairs
  let K := max Kr (max Kt Kp)
  have hK : 1 ≤ K := hKr.trans (le_max_left _ _)
  have hK₁ : Kt ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : Kp ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK₃ : Kr ≤ K := le_max_left _ _
  have hev : ∀ᶠ R : ℝ in atTop, ∀ U V : Set Site, Domain U → Domain V →
      radius U = R → R/3 ≤ radius V → radius V ≤ 3*R →
      WiredAt Transform.window k K (meso γ R) (R^(-η)) U V := by
    filter_upwards [macroscopic_clearance,htst,hpair,hrou,eventually_meso_clearance clearanceFraction_pos hγ,
      eventually_ge_atTop (1:ℝ)] with R hc ht' hp' hr hmeso hR U V hu hv heq hlo hhi
    let ℓ := meso γ R
    have hL : 1 ≤ ℓ := Real.one_le_rpow hR (by linarith)
    have hRR : 0 < R := zero_lt_one.trans_le hR
    have huL : R/3 ≤ radius U := by linarith
    have huH : radius U ≤ 3*R := by linarith
    have cu := hc U hu huL huH
    have cv := hc V hv hlo hhi
    have hInn {S : Set Site} (hS : disk (clearanceFraction*R) ⊆ S) : inner ℓ ⊆ S := by
      intro x hx
      apply hS
      have hh : euclideanRadius x ≤ 50*ℓ+1 := hx
      change euclideanRadius x ≤ clearanceFraction*R
      change 1604*ℓ ≤ clearanceFraction*R at hmeso
      linarith
    have hbTest : Kt*R^(-btest) ≤ K*R^(-η) :=
      mul_le_mul hK₁ (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg het))
        (Real.rpow_nonneg hRR.le _) (by linarith)
    have hbPair : Kp*R^(-bpair) ≤ K*(R^(-η))^2 := by
      rw [← Real.rpow_mul_natCast hRR.le,show -η*(↑(2:ℕ):ℝ) = -(2*η) by push_cast; ring]
      exact mul_le_mul hK₂ (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hep))
        (Real.rpow_nonneg hRR.le _) (by linarith)
    obtain ⟨pair,hpB⟩ := hp' U V hu hv heq hlo hhi
    obtain ⟨attach,rough⟩ := hr hv hlo hhi
    refine ⟨hL,hInn cu,hInn cv,⟨pair,hpB.trans hbPair⟩,
      (ht' U hu huL huH).trans hbTest,(ht' V hv hlo hhi).trans hbTest,?_,?_⟩
    · exact attach.trans (mul_le_mul_of_nonneg_right hK₃ (condArm_pos hv hL).le)
    · exact rough.trans (mul_le_mul_of_nonneg_right hK₃ (by positivity))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hev
  refine ⟨Transform.window,k,γ,K,R₀,Transform.window_valid,hk,hγ,hγ',hK,?_⟩
  intro U V hu hv hbig hlo hhi
  exact hR₀ (radius U) hbig U V hu hv rfl hlo hhi

theorem wiredPower_of_transform_circuit_and_RSW {c p q : ℝ} (hc : 0 < c)
    (power : Transform.TransformPower c) (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    (pairs : ∀ γ ∈ Ioo (0:ℝ) 1, ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β) :
    ∃ η : ℝ, 0 < η ∧ WiredPower η := by
  obtain ⟨k,γ,β,hk,hγ,hγ',hb,window⟩ := Transform.window_power_of_transform hc power
  obtain ⟨κ,hκ,couple⟩ := pairs γ ⟨hγ,hγ'⟩
  exact ⟨min β (κ/2),lt_min hb (by positivity),
    wiredPower_of_window_and_circuit hrs hwide hk hγ hγ' hb hκ window couple⟩

end
end KiwiLean.R398.Arm

namespace KiwiLean.R398

open Filter Real Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

/-- All ranked prefactors from the named radial transform, common
circuit coupling and local RSW. The rough disk-arm exponent is no
longer an input. -/
theorem oneArm_diameter_of_transform_and_RSW {c p q : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) (hrs : Arm.AttachmentRSW p)
    (hwide : Arm.WindowCrossRSW q)
    (pairs : ∀ γ ∈ Ioo (0:ℝ) 1, ∃ β : ℝ, 0 < β ∧ Arm.CommonCircuitPower γ β) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨η,hη,hw⟩ := Arm.wiredPower_of_transform_circuit_and_RSW hc power hrs hwide pairs
  obtain ⟨cstar,cdiam,hcs,hcd,hu,hd,hlim,C,hC,hbd⟩ := oneArm_diameter_of_wiredPower hη hw
  exact ⟨η,cstar,cdiam,hη,hcs,hcd,hu,hd,hlim,C,hC,hbd⟩

end
end KiwiLean.R398
