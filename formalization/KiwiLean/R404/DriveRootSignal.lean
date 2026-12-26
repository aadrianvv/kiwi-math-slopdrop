import KiwiLean.R404.DriveRootRegular

/-! Reading a physical contact from the shifted field. The projected
clearance vote is exact outside the original enlargement error. -/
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

local notation "crit" => siteLaw critical

def original (x : Site) (n : ℕ) := shiftConfig (-location x n)

theorem undo (x : Site) (n : ℕ) (ω : Config) :
    shiftConfig (location x n) (original x n ω) = ω := by
  ext q
  simp only [shiftConfig,original,neg_add_cancel_left]

theorem preserves (x : Site) (n : ℕ) :
    MeasurePreserving (original x n) (crit) (crit) := measurePreserving_shiftConfig _ _

def observed (k : ℕ) (x : Site) (W : ℕ → Set Site) (K : Set ℂ) (n : ℕ) :=
  original x n ⁻¹' ArcRead.hit W K (k*n)

theorem measured (k : ℕ) (x : Site) (W : ℕ → Set Site) (K : Set ℂ) (n : ℕ) :
    MeasurableSet (observed k x W K n) :=
  (preserves x n).measurable (ArcRead.observable _ _ _)

namespace Target
variable {K : Set ℂ} {W : ℕ → Set Site} {u : ℂ}
  {D : ∀ n, Pointed (sites n)} {F : ∀ n, Pointed (shifted k x n)}
  (h : Target k x K) (eq : ∀ n, (D n).toDiskMap = charts n)
  (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
  (matchF : ∀ n, Aligned (D (k*n)) (F n))

include h eq dir matchF

theorem signal (sep : ∀ᶠ n in atTop, Disjoint (sites n) (W n))
    (robust : ArcRead.Robust W K (fun n => k*n)) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ ε ∧
      ∀ ω ∉ E, vote δ (gap (F n) W K ω) =
        (observed k x W K n).indicator (fun _ => (1:ℝ)) ω := by
  obtain ⟨d,dp,room⟩ := h.seen_room eq dir matchF
  have large := h.toInside.scale
  obtain ⟨a,ap,cost⟩ := robust _ ep
  let δ := min 1 (min d ((a/2)*d/6))
  have p : 0 < δ := by unfold δ;positivity
  refine ⟨δ,p,?_⟩
  filter_upwards [cost,room,large.eventually (fits h.comp h.sub),large.eventually sep,
    large.eventually (eventually_ge_atTop (1:ℕ)),
    (tendsto_natCast_atTop_atTop.comp large).eventually (eventually_gt_atTop (4/a))]
    with n fee inner ok color big wide
  let H := ArcRead.hit W K (k*n)
  let S := ArcRead.near W K a (k*n)
  have mH : MeasurableSet H := ArcRead.observable _ _ _
  have mS : MeasurableSet S := ArcRead.observable _ _ _
  have mp := preserves x n
  exact ⟨original x n ⁻¹' (S \ H),mp.measurable (mS.diff mH),
    (mp.measureReal_preimage (mS.diff mH).nullMeasurableSet).trans_le fee,by
      intro ω clear
      by_cases hw : original x n ω ∈ H
      · have zero := hit_zero (F n) ok color hw
        rw [undo] at zero
        rw [indicator_of_mem (show ω ∈ observed k x W K n from hw),zero]
        simp [vote]
      have miss : original x n ω ∉ S := fun y => clear ⟨y,hw⟩
      have enough : 4 < a*(↑(k*n):ℝ) := (div_lt_iff₀' ap).mp wide
      have rat := (one_le_div p).mpr (far_positive h (F n) ok color dp p
        le_rfl big enough inner miss)
      rw [undo] at rat
      rw [indicator_of_notMem (show ω ∉ observed k x W K n from hw)]
      simp [vote,min_eq_left rat]⟩

#print axioms signal
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
