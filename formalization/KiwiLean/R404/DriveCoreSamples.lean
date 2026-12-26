import KiwiLean.R404.DriveConsistency

/-! Precompactness of the actual component on the regular samples.
Every sequence has a further subsequence converging in the pointed
kernel topology to a nondegenerate open domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric ChartPlan

private theorem sampled_limit {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config)
    (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (safe : ∀ n, coveredAt (P n) (ω n))
    {d L : ℝ} (dp : 0 < d) (late : -log d < L)
    (target : Tendsto (fun n => discount (P n) (ω n)) atTop (𝓝 d))
    {a : ℝ → ℝ} (ca : Continuous a)
    (lim : TendstoUniformlyOn (fun n => stopped (P n) (ω n)) a atTop (Icc 0 L)) :
    CoreLimit (fun n => actualCore (P n) (ω n)) (flow a (-log d) '' ball 0 1) := by
  have stop : Tendsto (fun n => clock (P n) (ω n) (U n).ncard) atTop (𝓝 (-log d)) := by
    simpa [discount] using (target.log dp.ne').neg
  have driver (e : ℝ) (ep : 0 < e) :
      ∀ᶠ n in atTop, ∀ j < (U n).ncard,
        |a (clock (P n) (ω n) j) - ChartPlan.start (P n) (ω n) j| ≤ e := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim e ep,
      stop.eventually_lt_const late] with n good short j hj
    have le := clock_mono (P n) (ω n) hj.le
    have base := (clock_zero (P n) (ω n)).symm.trans_le (clock_mono (P n) (ω n) (Nat.zero_le j))
    have step := good _ (show clock (P n) (ω n) j ∈ Icc 0 L from ⟨base,le.trans short.le⟩)
    rw [Real.dist_eq,stopped,min_eq_left le] at step
    exact step.le
  have mesh_lim : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have back_lim (r : ℝ) (rs : r < 1) := conformal_limit P ω (fun n => (U n).ncard)
    ca mesh_lim stop driver (fun _ => le_rfl) rs
  exact kernel_limit P ω dom back_lim tiny large stop (.of_forall safe)

theorem RegularSamples.compact {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    {P : ∀ n, ChartPlan (U n) (ε n) K A M b} {E : ℕ → Set Config}
    (samples : RegularSamples P E) (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (i : ℕ → ℕ) (li : Tendsto i atTop atTop) (ω : ℕ → Config) (hw : ∀ n, ω n ∉ E (i n)) :
    ∃ (k : ℕ → ℕ) (D : Set ℂ), Tendsto k atTop atTop ∧
      CoreLimit (fun n => actualCore (P (i (k n))) (ω (k n))) D := by
  obtain ⟨c,cp,lower⟩ := samples.positive
  let d := fun n => (P (i n)).discount (ω n)
  let a := fun n => (P (i n)).stopped (ω n)
  have self (n : ℕ) (x : ℝ) : |x-x| ≤ 1/((n:ℝ)+1) := by
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨k,v,L,f,high,vp,late,cf,one,_,first,_⟩ := paired (d:=d) (e:=d) (a:=a) (b:=a)
    cp (fun n => (P (i n)).discount_unit (ω n))
    (fun n => (lower _ _ (hw n)).trans (le_max_left _ _))
    (fun n => self n _) (fun n t _ => self n _) (samples.calm i li ω hw)
  exact ⟨k,_,high,sampled_limit (fun n => P (i (k n))) (ω ∘ k) (fun n => dom _)
    (tiny.comp (li.comp high)) (large.comp (li.comp high))
    (fun n => samples.cover _ _ (hw (k n))) vp late one cf first⟩

#print axioms RegularSamples.compact

end
end KiwiLean.R404.Triangular.Drive
