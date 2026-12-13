import KiwiLean.P4a.CylinderLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A uniform negative moment of the finite likelihoods forces the full
density to be positive almost everywhere. The full measures are equivalent. -/
namespace KiwiLean.P4a
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section

def negMoment (r x : ℝ) := ENNReal.ofReal (exp (-r * log x))

variable {Ω : Type} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C K r : ℝ} {F : Filtration ℕ m}

theorem measurable_negMoment (r : ℝ) : Measurable (negMoment r) :=
  (measurable_const.mul Real.measurable_log).exp.ennreal_ofReal

theorem limit_pos (hr : 0 < r) (hm : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 < f i x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, (∫⁻ x, negMoment r (f n x) ∂μ) ≤ ENNReal.ofReal K) :
    ∀ᵐ x ∂μ, 0 < g x := by
  let L (n : ℕ) (x : Ω) := negMoment r (f n x)
  have he (n : ℕ) : Measurable (L n) := (measurable_negMoment _).comp (hm n)
  have hi : (∫⁻ x, liminf (fun n ↦ L n x) atTop ∂μ) < ∞ :=
    (lintegral_liminf_le he).trans_lt ((liminf_le_of_frequently_le'
      (Eventually.of_forall hb).frequently).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [ht,ae_lt_top (Measurable.liminf he) hi.ne] with x hx hfin
  have hn := ge_of_tendsto hx (Eventually.of_forall (fun n ↦ (hp n x).le))
  apply lt_of_le_of_ne hn
  intro hzero
  rw [← hzero] at hx
  have ht' : Tendsto (fun n ↦ f n x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
      (Eventually.of_forall (fun n ↦ hp n x))
  have hd : Tendsto (fun n ↦ L n x) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp ht').const_mul_atBot_of_neg (neg_lt_zero.mpr hr)))
  exact hfin.ne hd.liminf_eq

def EquivalentL2 (μ ν : Measure Ω) : Prop :=
  ∃ g : Ω → ℝ, Measurable g ∧ MemLp g 2 μ ∧ (∀ᵐ x ∂μ, 0 < g x) ∧
    ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))

theorem EquivalentL2.equivalent (h : EquivalentL2 μ ν) : ν ≪ μ ∧ μ ≪ ν := by
  obtain ⟨g,hm,_,hp,rfl⟩ := h
  exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous'
    hm.ennreal_ofReal.aemeasurable (hp.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')⟩

theorem cylinder_positive [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hg : (⨆ i, F i) = m) (hm : StronglyAdapted F f) (hp : ∀ i x, 0 < f i x)
    (hb : ∀ i, (∫⁻ x, (ENNReal.ofReal (f i x))^2 ∂μ) ≤ ENNReal.ofReal C)
    (hr : 0 < r) (hn : ∀ n, (∫⁻ x, negMoment r (f n x) ∂μ) ≤ ENNReal.ofReal K)
    (he : ∀ i A, MeasurableSet[F i] A → ν A = ∫⁻ x in A, ENNReal.ofReal (f i x) ∂μ) :
    EquivalentL2 μ ν := by
  obtain ⟨g,hg',hg2,_,ht,hν⟩ :=
    cylinder_limit hg hm (fun i x ↦ (hp i x).le) hb he
  exact ⟨g,hg',hg2,limit_pos hr (fun i ↦ ((hm i).mono (F.le i)).measurable) hp ht hn,hν⟩

#print axioms limit_pos
#print axioms EquivalentL2.equivalent
#print axioms cylinder_positive
end
end KiwiLean.P4a
