import KiwiLean.R404.DriveEarly
import KiwiLean.R404.DriveDraw

/-! Uniform comparison to the whole stopped signal on a compact
horizon. The independent continuation is not needed in this step. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def stopped (t : ℝ) := driver P.toPlan ω (min t (clock P ω U.ncard))

theorem discount_unit : discount P ω ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
    ((clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))))⟩

theorem signal_local {ν : Config} (he : ∀ x ∈ U, ω x = ν x) :
    discount P ω = discount P ν ∧ stopped P ω = stopped P ν := by
  have terminal : clock P ω U.ncard = clock P ν U.ncard := by
    unfold clock time
    rw [P.toPlan.locality _ ω ν he]
  exact ⟨by rw [discount,discount,terminal],funext fun t => by
    rw [stopped,stopped,terminal]
    exact congrArg Prod.fst (read_stats P.toPlan _ (fun _ _ => 1) U.ncard P.first ω ν
      (by rwa [P.sites]))⟩

theorem readout {T : ℕ} {S h v e ρ δ : ℝ} {a : ℝ → ℝ}
    (ts : T ≤ S) (near : closeDriver P ω a S h) (matchup : |v - discount P ω| ≤ e)
    (calm : ω ∉ bad P.toPlan T ρ δ)
    (small : 2*e/exp (-(T:ℝ)) ≤ δ) (tiny : 2*mesh ε^2 ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    |a (min t (early v e)) - stopped P ω t| ≤ h+2*ρ := by
  let s := min t (early v e)
  let u := min t (clock P ω U.ncard)
  have nn (j) : 0 ≤ clock P ω j :=
    (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))
  obtain ⟨sp,su,diff⟩ := early_bound ht.1 ht.2 (nn U.ncard) matchup
  have st : s ≤ T := (min_le_left _ _).trans ht.2
  have ut : u ≤ T := (min_le_left _ _).trans ht.2
  have find : ∃ j ≤ U.ncard, s ∈ Icc (clock P ω j) (clock P ω (j+1)) := by
    rcases (su.trans (min_le_right _ _)).eq_or_lt with same|lt
    · exact ⟨_,le_rfl,same.ge,same.le.trans (clock_mono P ω (Nat.le_succ _))⟩
    obtain ⟨j,hj,hv⟩ := locate P ω sp _ lt
    exact ⟨j,hj.le,hv⟩
  obtain ⟨j,hj,hv⟩ := find
  have one := near j hj s hv (st.trans ts)
  have dur : s - clock P ω j ≤ δ :=
    (sub_le_sub hv.2 (le_refl _)).trans ((duration_bounds P ω j).2.trans tiny)
  have cm (x y : ℝ) (xp : 0 ≤ x) (le : x ≤ y) (yt : y ≤ T) (close : y-x ≤ δ) :
      |driver P.toPlan ω y - driver P.toPlan ω x| ≤ ρ := by
    apply le_of_not_ge
    intro high
    exact calm ⟨y,⟨xp.trans le,yt⟩,x,⟨xp,le.trans yt⟩,by rwa [abs_of_nonneg (sub_nonneg.mpr le)],high⟩
  have two := cm _ _ (nn j) hv.1 st dur
  have three := cm s u sp su ut (diff.trans small)
  change |a s - driver P.toPlan ω u| ≤ _
  rw [start] at one
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp one).1,(abs_le.mp one).2,(abs_le.mp two).1,
    (abs_le.mp two).2,(abs_le.mp three).1,(abs_le.mp three).2]

end ChartPlan
#print axioms ChartPlan.readout

end
end KiwiLean.R404.Triangular.Drive
