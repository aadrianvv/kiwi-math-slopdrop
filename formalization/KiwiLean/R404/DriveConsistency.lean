import KiwiLean.R404.DriveNormalSamples
import KiwiLean.R404.DrivePaired

/-! A compactness argument for physical tests. On the regular
samples, closeness of the two discounted clocks and the driving
paths through a fixed horizon forces closeness of the core test.
The two samples may have different lattice domains. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)

theorem consistent {E : ℕ → Set Config} (samples : RegularSamples P E)
    (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    {G : Set ℂ → ℝ} (g : DomainTest G) {h : ℝ} (hp : 0 < h) :
    ∃ T : ℕ, ∀ n ≥ T, ∀ m ≥ T, ∀ ω ∉ E n, ∀ ν ∉ E m,
      |(P n).discount ω - (P m).discount ν| ≤ 1/((T:ℝ)+1) →
      (∀ t ∈ Icc (0:ℝ) T, |(P n).stopped ω t - (P m).stopped ν t| ≤ 1/((T:ℝ)+1)) →
      |(P n).valueAt ω G - (P m).valueAt ν G| ≤ h := by
  by_contra! no
  choose i hi j hj ω hw ν hv near paths gap using no
  have li := tendsto_atTop_mono hi tendsto_id
  have lj := tendsto_atTop_mono hj tendsto_id
  obtain ⟨c,cp,lower⟩ := samples.positive
  have far (n) : c ≤ max ((P (i n)).discount (ω n)) ((P (j n)).discount (ν n)) :=
    (lower _ _ (hw n)).trans (le_max_left _ _)
  obtain ⟨k,d,L,f,high,dp,late,cf,one,two,first,second⟩ :=
    paired cp (fun n => (P (i n)).discount_unit (ω n)) far near paths (samples.calm i li ω hw)
  have a := ChartPlan.evaluate (fun n => P (i (k n))) (ω ∘ k) g (fun n => dom _)
    (tiny.comp (li.comp high)) (large.comp (li.comp high))
    (fun n => samples.cover _ _ (hw (k n))) dp late one cf first
  have b := ChartPlan.evaluate (fun n => P (j (k n))) (ν ∘ k) g (fun n => dom _)
    (tiny.comp (lj.comp high)) (large.comp (lj.comp high))
    (fun n => samples.cover _ _ (hv (k n))) dp late two cf second
  have fail := ge_of_tendsto' (a.sub b).abs (fun n => (gap (k n)).le)
  rw [sub_self,abs_zero] at fail
  exact hp.not_ge fail

#print axioms consistent

end
end KiwiLean.R404.Triangular.Drive
