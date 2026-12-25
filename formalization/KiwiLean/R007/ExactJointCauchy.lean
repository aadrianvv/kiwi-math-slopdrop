import KiwiLean.R007.ExactRankedAE

/-! A central lower bound eliminates all conditions on a candidate
limit. Even a choice of limiting function is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology

def JointSideCauchy (θ : ℝ) : Prop :=
  ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), CauchySeq
    (fun n => trueScaledPair θ n (indexedSide (temperature n) z.1)
      (indexedSide (temperature n) z.2))

theorem joint_limit_of_cauchy {θ p : ℝ} (hp : 0 < p)
    (floor : ∀ᶠ n in atTop, ∀ d e, |loc (temperature n) d| ≤ 1 → |loc (temperature n) e| ≤ 1 →
      p ≤ trueScaledPair θ n d e)
    (test : JointSideCauchy θ) :
    ∃ f : ℝ → ℝ → ℝ, JointLocalKernelAE θ f ∧
      ¬ ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), f z.1 z.2 = 0 := by
  let f := fun x y : ℝ => limUnder atTop (fun n => trueScaledPair θ n
    (indexedSide (temperature n) x) (indexedSide (temperature n) y))
  have L : JointLocalKernelAE θ f := test.mono fun _ h => h.tendsto_limUnder
  refine ⟨f, L, fun empty => ?_⟩
  let I := Ioo (-1 : ℝ) 1
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have pm : μ (I ×ˢ I) ≠ 0 := by
    have pos : volume I ≠ 0 := by
      unfold I
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
    rw [show μ = volume.prod volume by rfl, Measure.prod_prod]
    exact mul_ne_zero pos pos
  obtain ⟨z,hz,lim,zero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pm
    (ae_restrict_of_ae (Filter.Eventually.and L empty))
  have bounded (x : ℝ) (hx : x ∈ I) :
      ∀ᶠ n in atTop, |loc (temperature n) (indexedSide (temperature n) x)| ≤ 1 := by
    have h := (indexedSide_loc temperature temperature_pos temperature_large x).abs
    exact (h.eventually (gt_mem_nhds (abs_lt.mpr hx))).mono fun _ hn => hn.le
  have lower : p ≤ f z.1 z.2 := by
    apply ge_of_tendsto lim
    filter_upwards [floor,bounded _ hz.1,bounded _ hz.2] with n hn h₁ h₂
    exact hn _ _ h₁ h₂
  exact hp.not_ge (lower.trans_eq zero)

#print axioms joint_limit_of_cauchy
end KiwiLean.R007.BlockFourier.Temperature
