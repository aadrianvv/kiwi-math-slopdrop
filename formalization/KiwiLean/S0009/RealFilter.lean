import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Continuity from below for outer probabilities allows arbitrary
regularity conditions on sample paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma eventual_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} {c : ℝ} (p : c < P.real A) {Q : ℕ → Ω → Prop}
    (h : ∀ ω ∈ A, ∀ᶠ n in atTop, Q n ω) :
    ∀ᶠ n in atTop, c < P.real {ω ∈ A | Q n ω} := by
  let B (n : ℕ) := {ω ∈ A | ∀ m ≥ n, Q m ω}
  have M : Monotone B := fun _ _ e _ v => ⟨v.1,fun m d => v.2 m (e.trans d)⟩
  have E : A = ⋃ n, B n := by
    ext ω
    constructor
    · intro a
      obtain ⟨n,k⟩ := eventually_atTop.1 (h ω a)
      exact mem_iUnion.mpr ⟨n,a,k⟩
    intro b
    obtain ⟨n,hb⟩ := mem_iUnion.mp b
    exact hb.1
  obtain ⟨n,k⟩ : ∃ n, c < P.real (B n) := by
    by_contra! r
    have q := le_trans measureReal_nonneg (r 0)
    have G : P A ≤ ENNReal.ofReal c := by
      rw [E,M.measure_iUnion]
      exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) q).mpr (r n)
    exact p.not_ge ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) q).mp G)
  filter_upwards [eventually_ge_atTop n] with m d
  exact k.trans_le (measureReal_mono (fun _ hw => ⟨hw.1,hw.2 m d⟩))

lemma grid_decay {ε : ℝ} (p : 0 < ε) :
    Tendsto (fun K : ℕ => K * (exp 1 * (2*exp (-(ε*√K)/2)))) atTop (𝓝 0) := by
  have H : Tendsto (fun K : ℕ => ε*√K/2) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p).atTop_div_const
      (by norm_num)
  have L := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp H).const_mul
    (8*exp 1/ε^2)
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards with K
  simp only [Function.comp_apply,neg_div,mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

def UniformStep (f : ℝ → ℝ) (ε : ℝ) (K : ℕ) :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t| ≤ 1/K → |f s-f t| ≤ ε

lemma step_of_continuous {f : ℝ → ℝ} (c : Continuous f) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, UniformStep f ε K := by
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c.continuousOn : UniformContinuousOn f
      (Icc (0:ℝ) 1)) ε p
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)]
    with K k
  intro s hs t ht e
  simpa only [Real.dist_eq] using (h s hs t ht (by rw [Real.dist_eq];exact e.trans_lt k)).le

end KiwiLean.S0009
