import KiwiLean.R404.DriveArcFit
import KiwiLean.R404.DriveArcKernel

/-! Any uniformly good reconstruction determines the limiting
driver through its own comparison time. No condition on the
continuation of the signal beyond that time is required. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config) (k : ℕ → ℕ)
    (Z : ℕ → Set ℂ)
    {δ t : ℕ → ℝ} {a : ℕ → ℝ → ℝ} {L : ℝ} {f : ℝ → ℝ}
    (fit : ∀ n, Fit (P n) (ω n) L (δ n) (t n) (a n) (Z n) (k n))
    (small : Tendsto δ atTop (𝓝 0)) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (cf : Continuous f)
include fit small tiny cf

def Follows (a : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ v ∈ Icc 0 (t n), |f v-a n v| ≤ e

theorem follow
    (lim : TendstoUniformlyOn (fun n => (P n).stopped (ω n)) f atTop (Icc 0 L)) :
    Follows a t f := by
  intro e ep
  have pos : 0 < e/3 := by positivity
  obtain ⟨d,dp,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (cf.continuousOn (s:=Icc 0 L))) _ pos
  have fine : Tendsto (fun n => 2*mesh (ε n)^2) atTop (𝓝 0) := by
    simpa using (tiny.pow 2).const_mul 2
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim _ pos,small.eventually_lt_const pos,
    fine.eventually_lt_const dp] with n near sm short v hv
  have locate' : ∃ j ≤ k n, v ∈ Icc ((P n).clock (ω n) j) ((P n).clock (ω n) (j+1)) := by
    rcases lt_or_ge v ((P n).clock (ω n) (k n)) with l | l
    · obtain ⟨j,hj,h⟩ := (P n).locate (ω n) hv.1 _ l
      exact ⟨j,hj.le,h⟩
    exact ⟨_,le_rfl,l,hv.2.trans (fit n).span.2⟩
  obtain ⟨j,hj,h⟩ := locate'
  have bound := hv.2.trans (fit n).bound
  have mem : (P n).clock (ω n) j ∈ Icc 0 L :=
    ⟨((P n).clock_zero (ω n)).symm.trans_le ((P n).clock_mono (ω n) (Nat.zero_le _)),h.1.trans bound⟩
  have close := u v ⟨hv.1,bound⟩ _ mem (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact ((sub_le_sub_right h.2 _).trans ((P n).duration_bounds (ω n) j).2).trans_lt short)
  have le := hj.trans (fit n).level
  have q := near _ mem
  rw [Real.dist_eq,stopped,min_eq_left ((P n).clock_mono (ω n) le)] at q
  rw [Real.dist_eq] at close
  have x := ((fit n).driver _ le v h bound).trans sm.le
  unfold ChartPlan.start at x
  apply abs_le.mpr
  constructor <;> linarith only [(abs_lt.mp close).1,(abs_lt.mp close).2,
    (abs_le.mp x).1,(abs_le.mp x).2,(abs_lt.mp q).1,(abs_lt.mp q).2]

theorem fit_kernel {s : ℝ} (target : Tendsto t atTop (𝓝 s)) (path : Follows a t f)
    : CoreLimit Z (flow f s '' ball 0 1) := by
  have err : Tendsto (fun n => t n - (P n).clock (ω n) (k n)) atTop (𝓝 0) := by
    have fine : Tendsto (fun n => 2*mesh (ε n)^2) atTop (𝓝 0) := by
      simpa using (tiny.pow 2).const_mul 2
    exact squeeze_zero (fun n => sub_nonneg.mpr (fit n).span.1)
      (fun n => (sub_le_sub_right (fit n).span.2 _).trans
        ((P n).duration_bounds (ω n) (k n)).2) fine
  have stop : Tendsto (fun n => (P n).clock (ω n) (k n)) atTop (𝓝 s) := by
    simpa only [sub_sub_cancel,sub_zero] using target.sub err
  apply kernel P ω k Z (fun n => (fit n).inner) (fun n => (fit n).outer) small tiny cf
    (fun n => (fit n).level) stop
  intro e ep
  filter_upwards [small.eventually_lt_const (half_pos ep),path _ (half_pos ep)] with n sm near j hj
  have le := ((P n).clock_mono (ω n) hj.le).trans (fit n).span.1
  have pos := ((P n).clock_zero (ω n)).symm.trans_le ((P n).clock_mono (ω n) (Nat.zero_le j))
  have gap := (fit n).driver j (hj.le.trans (fit n).level) _
    (left_mem_Icc.mpr ((P n).clock_mono (ω n) (Nat.le_succ j))) (le.trans (fit n).bound)
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (near _ ⟨pos,le⟩) (gap.trans sm.le)).trans_eq (add_halves _))

#print axioms follow
#print axioms fit_kernel

end Shadow

end
end KiwiLean.R404.Triangular.Drive
