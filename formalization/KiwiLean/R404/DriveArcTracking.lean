import KiwiLean.R404.DriveArcCompare

/-! The secondary angle tracks the shifted comparison solution
to the same accuracy as the primary one. All indices up to and
including the first entry into the terminal layer are covered. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (ω : Config)


def Tracks (a f : ℝ → ℝ) (c d L r : ℝ) :=
  ∀ j ≤ T.hit ω d, ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)),
    v ≤ L → |a v + c + f v - T.angle ω j| ≤ r

theorem tracks {d L ρ r c : ℝ} {a f : ℝ → ℝ} (h : Reference d L (fun x => a x + c) f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ep : 0 < ε) (kp : 3072 ≤ K)
    (ap : 384 ≤ A) (ak : A ≤ K) (thin : 2*K*mesh ε ≤ d/10)
    (init : |(T.mark P.first).angle-c| ≤ ρ)
    (low : ∀ t ∈ Icc 0 L, -ρ ≤ a t + c + f t)
    (near : closeDriver P ω a L ρ) (paid : angleError P ω d L ρ ≤ r) :
    T.Tracks ω a f c d L r := by
  let u := mesh ε
  have up : 0 < u := mesh_pos ep
  have ap' : 0 ≤ A := by linarith
  have kp' : 1 ≤ K := by linarith
  have nn (i) : 0 ≤ clock P ω i :=
    (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))
  have pos (i) : 0 ≤ ∑ j ∈ Finset.range i, fee P ω j :=
    Finset.sum_nonneg fun j _ => fee_nonneg P ω ep kp' j
  intro k hk v hv vt
  have bound := hk.trans (T.hit_bound ω d)
  have old := hv.1.trans vt
  have cmp (i) (hi : i ≤ k) :
      T.gap ω c f i ≤ slack d ρ u K +
        penalty d u A (clock P ω i) (∑ j ∈ Finset.range i, fee P ω j) := by
    induction i with
    | zero =>
      have z : ChartPlan.start P ω 0 = 0 := by
        rw [real_lift P ω _ (Nat.zero_le _)]
        simp
      rw [gap,correction,z,sub_zero,clock_zero,h.1,sub_zero,Finset.sum_range_zero]
      apply init.trans
      have rp := (abs_nonneg _).trans init
      unfold penalty slack
      simp only [mul_zero,zero_div,add_zero]
      linarith only [rp,dp,show 0 ≤ (K+2)*u by positivity,
        show 0 ≤ π/d*(2*u^2) by positivity]
    | succ i ih =>
      have le := (clock_mono P ω hi).trans old
      have prior := ih (Nat.le_of_succ_le hi)
      have debit : 0 ≤ penalty d u A (clock P ω i) (∑ j ∈ Finset.range i, fee P ω j) := by
        have := nn i
        have pay := pos i
        unfold penalty
        positivity
      have s := T.compare ω h dp ds ep kp ap ak thin low (lt_of_lt_of_le hi hk) le
        (fun x hx => near i ((Nat.le_of_succ_le hi).trans bound) x hx (hx.2.trans le))
      apply s.trans
      apply (add_le_add_left (max_le prior (le_add_of_nonneg_right debit)) _).trans
      rw [Finset.sum_range_succ]
      unfold penalty inc u
      exact le_of_eq (by ring)
  have prev : T.gap ω c f k ≤ slack d ρ u K +
      penalty d u A L (4*K*u*visits P.toPlan.trace ε ω) := by
    apply (cmp k le_rfl).trans
    have less := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono bound) (f:=fee P ω) (fun j _ _ => fee_nonneg P ω ep kp' j)
    rw [fee_sum] at less
    unfold penalty u
    gcongr
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have dur : v - clock P ω k ≤ 2*mesh ε^2 :=
    (sub_le_sub hv.2 (le_refl _)).trans (duration_bounds P ω k).2
  have osc := (h.bound dp dl (nn k) hv.1 vt).trans
    (mul_le_mul_of_nonneg_left dur (by positivity))
  have local_bound := near k bound v hv vt
  apply le_trans _ paid
  apply abs_le.mpr
  unfold angleError
  unfold gap correction u at prev
  constructor <;> linarith only [(abs_le.mp prev).1,(abs_le.mp prev).2,
    (abs_le.mp local_bound).1,(abs_le.mp local_bound).2,(abs_le.mp osc).1,(abs_le.mp osc).2]

#print axioms tracks

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive
