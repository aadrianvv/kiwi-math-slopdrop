import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! No assumption that macroscopic critical cluster supports are pairwise
disjoint. If a positive-mass child would lie in two limiting parents, its
whole prelimit mass is eventually charged to the crowded sites in *every*
fixed small collar. Sending the collar to zero kills that event by Fatou.
No deterministic lower mass bound for a surviving child is required. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.GPSOwner

theorem wrong_parent_null {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (bad:Set Ω) (mb:MeasurableSet bad) (mass:Ω→ℝ≥0∞) (mm:Measurable mass) (positive:∀w∈bad,0<mass w)
    (pre:ℕ→Ω→ℝ≥0∞) (conv:∀ᵐ w ∂μ,Tendsto (fun n=>pre n w) atTop (𝓝 (mass w)))
    (crowd:ℕ→ℕ→Ω→ℝ≥0∞) (meas:∀k n,Measurable (crowd k n))
    (charge:∀k,∀ᵐ w ∂μ,w∈bad→∀ᶠ n in atTop,pre n w≤crowd k n w)
    (e:ℕ→ℝ≥0∞) (vanish:Tendsto e atTop (𝓝 0)) (budget:∀k,∀ᶠ n in atTop,∫⁻w,crowd k n w ∂μ≤e k):
    μ bad=0:=by
  let X:=bad.indicator mass
  have bound (k:ℕ):∫⁻w,X w ∂μ≤e k:=by
    have H:∀ᵐ w ∂μ,X w≤liminf (fun n=>crowd k n w) atTop:=by
      filter_upwards [conv,charge k] with w lim paid
      by_cases yes:w∈bad
      · rw [show X w=mass w from Set.indicator_of_mem yes _,←lim.liminf_eq]
        exact liminf_le_liminf (paid yes)
      · rw [show X w=0 from Set.indicator_of_notMem yes _];exact bot_le
    exact (lintegral_mono_ae H).trans ((lintegral_liminf_le (meas k)).trans (liminf_le_of_frequently_le' (budget k).frequently))
  have eq:(∫⁻w,X w ∂μ)=0:=le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds vanish bound) bot_le
  have ae:= (lintegral_eq_zero_iff (mm.indicator mb)).mp eq
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae] with w z
  intro mem
  exact (positive w mem).ne' ((Set.indicator_of_mem mem mass).symm.trans z)

#print axioms wrong_parent_null
end KiwiLean.R404.GPSOwner
