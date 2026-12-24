import KiwiLean.P4a.SuperDensity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Uniform projected p-moments pass to the actual countable density by
the almost-sure likelihood martingale limit and lower semicontinuity. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    {f : ℕ → Ω → ℝ} {C K B r p : ℝ} {F : Filtration ℕ m}

theorem cylinder_super [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hg : (⨆ i, F i) = m) (hm : StronglyAdapted F f) (hp : ∀ i x, 0 < f i x)
    (hb : ∀ i, (∫⁻ x, (ENNReal.ofReal (f i x))^2 ∂μ) ≤ ENNReal.ofReal C)
    (hr : 0 < r) (hn : ∀ n, (∫⁻ x, negMoment r (f n x) ∂μ) ≤ ENNReal.ofReal K)
    (hex : 2 < p) (hu : ∀ n, (∫⁻ x, (ENNReal.ofReal (f n x))^p ∂μ) ≤ ENNReal.ofReal B)
    (he : ∀ i A, MeasurableSet[F i] A → ν A = ∫⁻ x in A, ENNReal.ofReal (f i x) ∂μ) :
    SuperDensity μ ν := by
  obtain ⟨g,hg',_,_,ht,hν⟩ := cylinder_limit hg hm (fun i x ↦ (hp i x).le) hb he
  have hf (i : ℕ) : Measurable (f i) := ((hm i).mono (F.le i)).measurable
  refine ⟨p,hex,g,hg',?_,limit_pos hr hf hp ht hn,hν⟩
  have h0 : 0 < p := by linarith
  have h1 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr h0).ne'
  have hnorm (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top
      (hf n).aestronglyMeasurable,ENNReal.toReal_ofReal h0.le]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    simp_rw [Real.enorm_eq_ofReal (hp n _).le]
    exact hu n
  exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm)
    (fun n ↦ (hf n).aestronglyMeasurable) hg'.aestronglyMeasurable ht).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

#print axioms cylinder_super
end
end KiwiLean.P4a
