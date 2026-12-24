import KiwiLean.P4a.LargeRows
import KiwiLean.P4a.L2Kernel

/-! A positive subsolution of the integral operator from strict positivity
of the kernel alone, without a lower bound uniform over the state space. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {k : S × S → ℝ}

private theorem measured_minorant (hm : Measurable k)
    (hk : MemLp k 2 (μ.prod μ)) (hp : ∀ᵐ z ∂μ.prod μ, 0 < k z) (hu : μ ≠ 0) :
    ∃ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) ∧ f ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c * f x ≤ kernelOp μ k f x := by
  obtain ⟨a,ha,E,hE,hpE,hb⟩ := large_rows hm hp hu
  let f := indicatorConstLp 2 hE (measure_ne_top μ _) (1:ℝ)
  have he : ⇑f =ᵐ[μ] E.indicator (fun _ ↦ (1:ℝ)) := indicatorConstLp_coeFn
  have hn : ∀ᵐ x ∂μ, 0 ≤ f x :=
    he.mono fun x hx ↦ by rw [hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hx : f ≠ 0 := by
    have hh : ⟪f,f⟫ = μ.real E :=
      (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hE hE).trans
        (by rw [inter_self])
    intro h
    rw [h,inner_zero_left] at hh
    exact hpE.ne hh
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hu).ne' (measure_ne_top μ _)
  refine ⟨f,hn,hx,μ.real univ / 2 * a,by positivity,?_⟩
  filter_upwards [he,kernelOp_apply hk f,kernelOp_integrable hk f,
    Measure.ae_ae_of_ae_prod hp] with x hex hxv hix hpx
  have hg : 0 ≤ᵐ[μ] (fun y ↦ k (x,y) * f y) :=
    (hpx.and hn).mono (fun _ h ↦ mul_nonneg h.1.le h.2)
  rw [hex,hxv]
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem hxE,mul_one]
    let B := E ∩ {y | a ≤ k (x,y)}
    have hmB : MeasurableSet B :=
      hE.inter (measurableSet_le measurable_const (hm.comp measurable_prodMk_left))
    refine (mul_le_mul_of_nonneg_right (hb x hxE) ha.le).trans ?_
    change μ.real B * a ≤ _
    rw [← smul_eq_mul,← integral_indicator_const a hmB]
    refine integral_mono_ae ((integrable_const a).indicator hmB) hix ?_
    filter_upwards [he,hg] with y hy hgy
    by_cases h : y ∈ B
    · rw [indicator_of_mem h,hy,indicator_of_mem h.1,mul_one]
      exact h.2
    rw [indicator_of_notMem h]
    exact hgy
  rw [indicator_of_notMem hxE,mul_zero]
  exact integral_nonneg_of_ae hg

theorem kernelOp_minorant (hk : MemLp k 2 (μ.prod μ)) (hp : ∀ᵐ z ∂μ.prod μ, 0 < k z)
    (hu : μ ≠ 0) :
    ∃ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) ∧ f ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c * f x ≤ kernelOp μ k f x := by
  have he := hk.coeFn_toLp
  rw [kernelOp_congr hk he.symm]
  apply measured_minorant (Lp.stronglyMeasurable _).measurable (Lp.memLp _) _ hu
  exact (he.and hp).mono fun _ h ↦ h.1.symm ▸ h.2

#print axioms kernelOp_minorant
end
end KiwiLean.P4a
