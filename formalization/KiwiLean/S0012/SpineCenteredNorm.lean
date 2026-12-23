import KiwiLean.S0012.SpineCenteredDecay
import KiwiLean.S0012.SpineLinear
import Mathlib.Analysis.SpecificLimits.Basic

/-! Any desired L² decay factor is eventually attained uniformly over
centered tests with bounded-W support. No mixing theorem is an input. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem bounded_centered_spine_norm
    (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (m : ℝ) (hm : 1<m)
    (hSum : ∀ n,∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T)
    (R ε : ℝ) (hR : 0≤R) (hε : 0<ε) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    ∃ n : ℕ, 0<n ∧ ∀ (g : Tree→ℝ), Measurable g→
      (∀ T,R<w T→g T=0) → MemLp g 2 Q →
      (∫ T,g T ∂Q=0) →
      MemLp (spineAverageReal w g n) 2 Q ∧
        lpNorm (spineAverageReal w g n) 2 Q≤ε*lpNorm g 2 Q := by
  dsimp only
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  obtain ⟨C,hC,hDecay⟩:=bounded_centered_spine_energy ν w hw hWp hwp m hm hSum
  let c := C.toReal*(R+1)
  have hc : 0≤c := mul_nonneg ENNReal.toReal_nonneg (by linarith)
  have hm0 : 0<m := zero_lt_one.trans hm
  have invlt : m⁻¹<1 := (inv_lt_one₀ hm0).mpr hm
  have hlim : Tendsto (fun n : ℕ => (m⁻¹)^n*c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hm0.le) invlt).mul_const c
  obtain ⟨n,hn,hN⟩:=((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds (show 0<ε^2 by positivity)))).exists
  refine ⟨n,hn,?_⟩
  intro g hg hs hgLp hgmean
  have hGmean : ∫ T,w T*g T ∂gw ν=0 := by
    rw [←spine_real_integral ν w g hw hWp]; exact hgmean
  have H := hDecay R hR g hg hs hgLp hGmean n
  have hFactor : ENNReal.ofReal ((m^n)⁻¹)*C*(ENNReal.ofReal R+1)≤ENNReal.ofReal (ε^2) := by
    rw [←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_one,←ENNReal.ofReal_add hR zero_le_one,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [←inv_pow,mul_assoc]
    exact hN.le
  let h : Tree→ℝ := ε • g
  have hh : MemLp h 2 Q := hgLp.const_smul ε
  have hP : Measurable (spineAverageReal w g n) :=
    (measurable_generationTestReal n (hw.mul hg)).div (measurable_generationTestReal n hw)
  have e : (∫⁻ T,ENNReal.ofReal ((h T)^2) ∂Q)=
      ENNReal.ofReal (ε^2)*∫⁻ T,ENNReal.ofReal ((g T)^2) ∂Q := by
    have H (T : Tree) : ENNReal.ofReal ((h T)^2)=ENNReal.ofReal (ε^2)*ENNReal.ofReal ((g T)^2) := by
      unfold h
      rw [Pi.smul_apply,smul_eq_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [H]
    rw [lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal]
  have hE : (∫⁻ T,ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂Q)≤∫⁻ T,ENNReal.ofReal ((h T)^2) ∂Q := by
    rw [e]
    exact H.trans (mul_le_mul_left hFactor _)
  have B := real_L2norm_bound_of_energy Q _ _ hP hh hE
  rw [show lpNorm h 2 Q=ε*lpNorm g 2 Q by unfold h; rw [lpNorm_const_smul]; change ‖ε‖*lpNorm g 2 Q=ε*lpNorm g 2 Q; rw [Real.norm_of_nonneg hε.le]] at B
  exact B

#print axioms bounded_centered_spine_norm
end
end KiwiLean.S0012
