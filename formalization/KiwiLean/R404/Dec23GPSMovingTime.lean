import KiwiLean.R404.ShortcutWeakVaryingClock
import Mathlib.Topology.UnitInterval

/-! A working cofinal time-slice theorem. Small meshes require no exact
physical calibration. This yields arbitrary locally moving times, not just fixed ones. -/
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404.CofinalJ1

abbrev GPSClockWindow (τ : ℝ) := Set.Icc (τ-1) (τ+1)

def gpsClampClock (τ t : ℝ) : GPSClockWindow τ :=
  ⟨max (τ-1) (min (τ+1) t), le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩

theorem continuous_gpsClampClock (τ : ℝ) : Continuous (gpsClampClock τ) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem gpsClampClock_val {τ t : ℝ} (ht : t ∈ Icc (τ-1) (τ+1)) :
    (gpsClampClock τ t : ℝ) = t := by
  change max (τ-1) (min (τ+1) t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem tendsto_varying_gps_absolute_clock {τ : ℝ} {S : Type*} [PseudoMetricSpace S]
    (x : ℕ → ℝ → S) (y : ℝ → S) (clock : ℕ → GPSClockWindow τ ≃ GPSClockWindow τ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 τ)) (hy : ContinuousAt y τ)
    (hAlign : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
      dist (clock n s) s < ε ∧ dist (x n (clock n s).val) (y s.val) < ε) :
    Tendsto (fun n => x n (t n)) atTop (𝓝 (y τ)) := by
  have ht' := (continuous_gpsClampClock τ).continuousAt.tendsto.comp ht
  have hτ : (gpsClampClock τ τ : ℝ) = τ := gpsClampClock_val ⟨by linarith, by linarith⟩
  have hy' : ContinuousAt (fun s : GPSClockWindow τ => y s.val) (gpsClampClock τ τ) := by
    have hyAt : ContinuousAt y (gpsClampClock τ τ).val := by simpa only [hτ] using hy
    exact hyAt.comp (continuous_subtype_val.continuousAt (x := gpsClampClock τ τ))
  have h := tendsto_at_varying_clock_of_uniform_alignment
    (fun (n : ℕ) (s : GPSClockWindow τ) => x n s.val) (fun s : GPSClockWindow τ => y s.val)
    clock ht' hy' hAlign
  rw [hτ] at h
  apply h.congr'
  have H := ht (Ioo_mem_nhds (show τ-1 < τ by linarith) (show τ < τ+1 by linarith))
  filter_upwards [H] with n hn
  simp only [Function.comp_apply, gpsClampClock_val (Ioo_subset_Icc_self hn)]

/-- The probability-law version of the published GPS trajectory
ingredients (custom trajectory topology encoded by its metric). The J1
restriction clause is used at typical limit paths at a fixed clock,
where one may choose the surrounding window with deterministic
continuity endpoints. It refers only to the topology of deterministic
convergent trajectories, not a coupling of their measures. -/
abbrev Bias := Set.Icc (0 : ℝ) 1

/-- Only topology and pushforward laws of the continuous and discrete systems
are supplied. Timing, mesh laws, and bias calibration are separate inputs. -/
structure GPSCofinalTrajectoryInput {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    (encoded : ∀ R : ℝ, 0 < R → Bias → ProbabilityMeasure State)
    (law : ℝ → ProbabilityMeasure State) (time : ℝ → Bias → ℝ) where
  eval : Traj → ℝ → State
  measurable_eval : ∀ t, Measurable (fun x => eval x t)
  mesh : ∀ R : ℝ, 0 < R → ProbabilityMeasure Traj
  limit : ProbabilityMeasure Traj
  trajectoryWeak : ∀ (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
    Tendsto (fun n => mesh (R n) (hR₀ n)) atTop (𝓝 limit)
  meshSlice : ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (p : Icc (0 : ℝ) 1), (p : ℝ) ∈ Ioo (0 : ℝ) 1 →
    MeasurePreserving (fun x => eval x (time R p))
      (mesh R hR : Measure Traj) (encoded R hR p : Measure State)
  limitSlice : ∀ τ, MeasurePreserving (fun x => eval x τ) (limit : Measure Traj) (law τ : Measure State)
  continuousAt : ∀ τ, ∀ᵐ y ∂(limit : Measure Traj), ContinuousAt (eval y) τ
  align_window : ∀ τ y, ContinuousAt (eval y) (τ-1) → ContinuousAt (eval y) (τ+1) →
    ∀ x : ℕ → Traj, Tendsto x atTop (𝓝 y) →
    ∃ clock : ℕ → GPSClockWindow τ ≃ GPSClockWindow τ,
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
        dist (clock n s) s < ε ∧ dist (eval (x n) (clock n s).val) (eval y s.val) < ε

theorem GPSCofinalTrajectoryInput.to_weakStateLimit {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {encoded : ∀ R : ℝ, 0 < R → Bias → ProbabilityMeasure State}
    {law : ℝ → ProbabilityMeasure State} {time : ℝ → Bias → ℝ}
    (raw : GPSCofinalTrajectoryInput (Traj := Traj) encoded law time) :
    ∀ (p : ℝ → Bias) (τ : ℝ), (∀ᶠ R in atTop, (p R : ℝ) ∈ Ioo (0 : ℝ) 1) →
    Tendsto (fun R => time R (p R)) atTop (𝓝 τ) →
    ∀ (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
      Tendsto (fun n => encoded (R n) (hR₀ n) (p (R n))) atTop (𝓝 (law τ)) := by
  intro p τ hInter hTime R hR₀ hR
  let μn (n : ℕ) := raw.mesh (R n) (hR₀ n)
  let t (n : ℕ) := time (R n) (p (R n))
  let Fn (n : ℕ) (x : Traj) := raw.eval x (t n)
  let Fn' (x : Traj) := raw.eval x τ
  let νn (n : ℕ) : ProbabilityMeasure State :=
    ⟨(μn n : Measure Traj).map (Fn n),
      (Measure.isProbabilityMeasure_map_iff (raw.measurable_eval (t n)).aemeasurable).mpr inferInstance⟩
  have hLaw (n : ℕ) : MeasurePreserving (Fn n) (μn n : Measure Traj) (νn n : Measure State) :=
    ⟨raw.measurable_eval (t n), rfl⟩
  let Good (y : Traj) : Prop := ContinuousAt (raw.eval y) τ ∧
    ∀ x : ℕ → Traj, Tendsto x atTop (𝓝 y) →
      ∃ clock : ℕ → GPSClockWindow τ ≃ GPSClockWindow τ,
        ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
          dist (clock n s) s < ε ∧ dist (raw.eval (x n) (clock n s).val) (raw.eval y s.val) < ε
  have hGood : ∀ᵐ y ∂(raw.limit : Measure Traj), Good y := by
    filter_upwards [raw.continuousAt τ, raw.continuousAt (τ-1), raw.continuousAt (τ+1)]
      with y h h₁ h₂
    exact ⟨h, raw.align_window τ y h₁ h₂⟩
  let Bad := {y | ¬ Good y}
  have hBad : (raw.limit : Measure Traj) Bad = 0 := ae_iff.mp hGood
  have hWeak := tendsto_probabilityMeasure_of_varying_map (raw.trajectoryWeak R hR₀ hR)
    Fn Fn' hLaw (raw.limitSlice τ) Bad hBad (fun k x y hk hx hy => by
      have hy' : Good y := not_not.mp hy
      obtain ⟨clock, hClock⟩ := hy'.2 x hx
      exact tendsto_varying_gps_absolute_clock
        (fun n => raw.eval (x n)) (raw.eval y) clock ((hTime.comp hR).comp hk) hy'.1 hClock)
  apply hWeak.congr'
  filter_upwards [hR.eventually hInter, hR.eventually raw.meshSlice] with n hn hRmes
  have H := hRmes (hR₀ n) (p (R n)) hn
  exact Subtype.ext H.map_eq

#print axioms GPSCofinalTrajectoryInput.to_weakStateLimit


end KiwiLean.R404.CofinalJ1
