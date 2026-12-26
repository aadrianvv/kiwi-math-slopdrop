import KiwiLean.R404.DriveRootVote
import KiwiLean.R404.DriveArcRegular

/-! Convergence of the actual contact event for any connected probe
with an arbitrary interior lattice anchor, assuming the enlargement
error vanishes. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}
open TileDomain.Mapping

namespace Target
variable {K : Set ℂ} {W : ℕ → Set Site} {u : ℂ}
  {D : ∀ n, Pointed (sites n)} {F : ∀ n, Pointed (shifted k x n)}
  {width : ℕ → ℝ} {w : ℝ} (h : Target k x K)
  (eq : ∀ n, (D n).toDiskMap = charts n)
  (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
  (matchF : ∀ n, Aligned (D (k*n)) (F n))

local notation "crit" => siteLaw critical
include h eq dir

theorem price (lim : Tendsto width atTop (𝓝 w))
    (paint : ∀ᶠ n in atTop, Painting (D n) (W n) (width n))
    (robust : ArcRead.Robust W K (fun n => k*n)) :
    ∃ L, Tendsto (fun n => (crit).real (ArcRead.hit W K (k*n))) atTop (𝓝 L) := by
  choose F same using fun n => aligned (D (k*n)) (Square.domain _) (h.toInside.mem n)
  obtain ⟨d,dp,room⟩ := h.seen_room eq dir same
  have large := h.toInside.scale
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos : 0 < ε/4 := by positivity
  obtain ⟨a,ap,cost⟩ := robust _ pos
  let δ := min 1 (min d ((a/2)*d/6))
  have p : 0 < δ := by unfold δ;positivity
  obtain ⟨L,limit⟩ := h.vote_limit eq dir same lim paint p
  let f := fun n ω => vote δ (gap (F n) W K (shiftConfig (location x n) ω))
  let v := fun n => ∫ ω, f n ω ∂crit
  have good : ∀ᶠ n in atTop, |v n - (crit).real (ArcRead.hit W K (k*n))| ≤ ε/4 := by
    filter_upwards [cost,room,large.eventually (fits h.comp h.sub),large.eventually paint,
      large.eventually (eventually_ge_atTop (1:ℕ)),
      (tendsto_natCast_atTop_atTop.comp large).eventually (eventually_gt_atTop (4/a))]
      with n fee inner ok color big wide
    let H := ArcRead.hit W K (k*n)
    let S := ArcRead.near W K a (k*n)
    let g := H.indicator (fun _ => (1:ℝ))
    have c : Continuous (vote δ) := by unfold vote;fun_prop
    have mf : Measurable (f n) := c.measurable.comp ((h.gap_measurable W n (F n)).comp
      (measurePreserving_shiftConfig critical _).measurable)
    have mH : MeasurableSet H := ArcRead.observable _ _ _
    have mS : MeasurableSet S := ArcRead.observable _ _ _
    have mg : Measurable g := measurable_const.indicator mH
    have fg (ω) : g ω ∈ Icc (0:ℝ) 1 := by by_cases hw : ω ∈ H <;> simp [g,hw]
    have close (ω) (out : ω ∉ S \ H) : |f n ω - g ω| ≤ 0 := by
      by_cases hw : ω ∈ H
      · have zero := hit_zero (F n) ok color.separate hw
        simp [f,g,hw,zero,vote]
      have miss : ω ∉ S := fun y => out ⟨y,hw⟩
      have enough : 4 < a*(↑(k*n):ℝ) := (div_lt_iff₀' ap).mp wide
      have rat := (one_le_div p).mpr (far_positive h (F n) ok color.separate dp p
        le_rfl big enough inner miss)
      simp [f,g,hw,vote,min_eq_left rat]
    have cmp := bounded_mean mf mg (fun _ => vote_unit p (clearance_unit _ _).1) fg
      (mS.diff mH) le_rfl close
    unfold g at cmp
    rw [integral_indicator mH,setIntegral_const,smul_eq_mul,mul_one,zero_add] at cmp
    exact cmp.trans fee
  have vg : CauchySeq v := limit.cauchySeq
  obtain ⟨A,bound⟩ := Metric.cauchySeq_iff.mp vg _ pos
  obtain ⟨B,hB⟩ := eventually_atTop.mp good
  refine ⟨max A B,?_⟩
  intro m hm n hn
  obtain ⟨a₁,a₂⟩ := max_le_iff.mp hm
  obtain ⟨b₁,b₂⟩ := max_le_iff.mp hn
  have diff := bound m a₁ n b₁
  rw [Real.dist_eq,abs_lt] at diff ⊢
  obtain ⟨lm,um⟩ := abs_le.mp (hB m a₂)
  obtain ⟨ln,un⟩ := abs_le.mp (hB n b₂)
  constructor <;> linarith only [lm,um,ln,un,diff.1,diff.2,ep]

#print axioms price
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
