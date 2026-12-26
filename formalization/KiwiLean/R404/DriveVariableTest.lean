import KiwiLean.R404.DriveCoreSamples

/-! Convergence of tests that also depend on mesh or chart.
Stability under kernel convergence implies uniform approximation
outside the exceptional set already used for tightness. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

structure VariableTest (F : ℕ → Set ℂ → ℝ) (G : Set ℂ → ℝ) : Prop where
  unit : ∀ n D, F n D ∈ Icc (0:ℝ) 1
  kernel : ∀ (i : ℕ → ℕ), Tendsto i atTop atTop → ∀ A D, CoreLimit A D →
    Tendsto (fun n => F (i n) (A n)) atTop (𝓝 (G D))

theorem VariableTest.uniform {F : ℕ → Set ℂ → ℝ} {G : Set ℂ → ℝ}
    (f : VariableTest F G) (g : DomainTest G)
    {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    {P : ∀ n, ChartPlan (U n) (ε n) K A M b} {E : ℕ → Set Config}
    (samples : RegularSamples P E) (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop) {h : ℝ} (hp : 0 < h) :
    ∀ᶠ n in atTop, ∀ ω ∉ E n, |(P n).valueAt ω (F n) - (P n).valueAt ω G| ≤ h := by
  by_contra no
  have bad := frequently_atTop.mp (not_eventually.mp no)
  push Not at bad
  choose i big ω good fail using bad
  have high := tendsto_atTop_mono big tendsto_id
  obtain ⟨k,D,hk,lim⟩ := samples.compact dom tiny large i high ω good
  have a := f.kernel _ (high.comp hk) _ _ lim
  have b := g.kernel _ _ lim
  have le := ge_of_tendsto' (a.sub b).abs (fun n => (fail (k n)).le)
  rw [sub_self,abs_zero] at le
  exact hp.not_ge le

theorem bounded_mean {f g : Config → ℝ} (mf : Measurable f) (mg : Measurable g)
    (u : ∀ ω, f ω ∈ Icc (0:ℝ) 1) (v : ∀ ω, g ω ∈ Icc (0:ℝ) 1)
    {E : Set Config} (me : MeasurableSet E) {h : ℝ} (hp : 0 ≤ h)
    (cmp : ∀ ω ∉ E, |f ω - g ω| ≤ h) :
    |(∫ ω, f ω ∂crit) - ∫ ω, g ω ∂crit| ≤ h + (crit).real E := by
  let c := E.indicator (fun _ => (1:ℝ))
  have ok {b : Config → ℝ} (mb : Measurable b)
      (bb : ∀ ω, b ω ∈ Icc (0:ℝ) 1) : Integrable b crit :=
    Integrable.mono' (integrable_const 1) mb.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (bb ω).1];exact (bb ω).2)
  have hc : Integrable c crit := by
    apply ok (measurable_const.indicator me)
    intro ω
    by_cases mem : ω ∈ E <;> simp [mem]
  have err (ω) : ‖f ω - g ω‖ ≤ h + c ω := by
    rw [Real.norm_eq_abs]
    by_cases mem : ω ∈ E
    · rw [show c ω = 1 from indicator_of_mem mem _,abs_le]
      constructor <;> linarith only [hp,(u ω).1,(u ω).2,(v ω).1,(v ω).2]
    rw [show c ω = 0 from indicator_of_notMem mem _,add_zero]
    exact cmp _ mem
  rw [← integral_sub (ok mf u) (ok mg v),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ((ok mf u).sub (ok mg v)).norm ((integrable_const h).add hc) err).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const h) hc,integral_const,probReal_univ,one_smul]
  unfold c
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]

#print axioms VariableTest.uniform
#print axioms bounded_mean

end
end KiwiLean.R404.Triangular.Drive
