import KiwiLean.R404.DriveArcFit
import KiwiLean.R404.DriveCharges
import KiwiLean.R404.DriveTolerance

/-! The two charges for locating a restricted component are
an outer ring failure at a fixed width and an occupation debit
that vanishes for each fixed clipping scale. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

theorem width_choice {δ η p : ℝ} (bp : 0 < ringExponent p) (dp : 0 < δ) (hp : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ 3*r ≤ 1/10000 ∧ r/10 ≤ δ ∧
      3*(3*r)^(1/2:ℝ) ≤ δ ∧ 3*(3*r)^(1/2:ℝ) < 1 ∧ ringBudget p*(3*r)^(ringExponent p) < η := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have lim : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝 0) := by
    have idlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using idlim.const_mul 3
  have size : Tendsto (fun r : ℝ => 3*(3*r)^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [← Real.sqrt_eq_rpow]
    simpa using lim.sqrt.const_mul 3
  have cost : Tendsto (fun r : ℝ => ringBudget p*(3*r)^(ringExponent p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow bp.ne'] using (lim.rpow_const (Or.inr bp.le)).const_mul (ringBudget p)
  apply Eventually.exists (f:=𝓝[>] 0)
  filter_upwards [pos,lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/10000),
    lim.eventually_lt_const dp,size.eventually_lt_const dp,size.eventually_lt_const zero_lt_one,
    cost.eventually_lt_const hp] with r a b e f g h
  exact ⟨a,b.le,by linarith,f.le,g,h⟩

local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {K p q C c : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K 3072 (ringBudget p) (ringExponent p))
    (T : ∀ n, TrackArc (P n) p)
    (dom : ∀ n, Domain (U n))
    (ctl : ∀ n, Controlled (P n).toPlan.trace (radius (U n) ^ (-q)) (ringExponent p) C)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (bp : 0 < ringExponent p) (kp : 3072 ≤ K) (cp : 0 < C)
    (init : Tendsto (fun n => ((T n).mark (P n).first).angle) atTop (𝓝 c))
include dom ctl large qp bp kp cp init

theorem fee_control {L d r δ η : ℝ} (hp : 0 < η) (dp : 0 < d) (dr : d ≤ r/10)
    (rp : 0 < r) (rs : 3*r ≤ 1/10000) (rd : r/10 ≤ δ)
    (tiny : 3*(3*r)^(1/2:ℝ) ≤ δ) (sm : 3*(3*r)^(1/2:ℝ) < 1)
    (cost : ringBudget p*(3*r)^(ringExponent p) < η) :
    ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < 2*η ∧
      ∀ ω ∉ E, (P n).clock ω (U n).ncard ≤ L → ∀ a f : ℝ → ℝ,
      Reference d L (fun x => a x + c) f → (∀ t ∈ Icc 0 L, 0 ≤ a t + c + f t) →
      (P n).closeDriver ω a L (r/10) →
      ∃ i, Fit (P n) ω L δ (moment a f c L r) a ((T n).actual ω) i := by
  have lim := (tendsto_rpow_neg_atTop (Transform.Stop.rate_pos qp bp)).comp large
  have tail : Tendsto (fun n => (π/d*(4*K*C*(1+1/q))*radius (U n) ^
      (-Transform.Stop.rate q (ringExponent p)))/(r/2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (lim.const_mul (π/d*(4*K*C*(1+1/q)))).div_const (r/2)
  have fine := large.eventually (affordable (K:=K) (A:=3072) (C:=C) (T:=L)
    qp bp rp dp dr (lt_add_one (outerPrice r 1)))
  filter_upwards [fine,tail.eventually_lt_const hp,Metric.tendsto_nhds.mp init _
    (by positivity : 0 < r/10)] with n ok small angle
  rw [Real.dist_eq] at angle
  obtain ⟨big,late,er,thin,free,_⟩ := ok
  have pos := zero_lt_one.trans_le big
  have ep : 0 < radius (U n)^(-q) := by positivity
  have one : 1 ≤ K := by linarith
  obtain ⟨F,mf,cheap,good⟩ := (T n).price (3*r) (dom n) ep (by linarith) rs sm
  let G := {ω | r/2 ≤ reflectingCost (P n).toPlan d ω}
  have me : MeasurableSet G := measurableSet_le measurable_const
    (finite_local_measurable (dom n).1 (show Reads (U n) (reflectingCost (P n).toPlan d) from
      fun ω ν he => congrArg (chargePart K d (radius (U n) ^ (-q)))
        (visits_local (P n).toPlan.trace _ ω ν he)))
  have fee := reflected_tail (P n).toPlan (dom n).1 (ctl n) big qp cp one dp
    (by positivity : 0 < r/2)
  refine ⟨F ∪ G,mf.union me,(measureReal_union_le ..).trans_lt ?_,?_⟩
  · have g : (crit).real G < η := fee.trans_lt small
    linarith only [g,cheap,cost]
  intro ω clear early a f ref low near
  have paid : (P n).angleError ω d L (r/10) ≤ r := by
    have lowfee : reflectingCost (P n).toPlan d ω < r/2 :=
      lt_of_not_ge (fun m => clear (Or.inr m))
    unfold ChartPlan.angleError penalty
    unfold reflectingCost chargePart at lowfee
    unfold baseError at free
    linarith only [lowfee,free]
  have fit := (T n).tracks ω ref dp (by linarith) ep kp (by norm_num) kp thin angle.le
    (fun t ht => (neg_nonpos.mpr (by positivity)).trans (low t ht)) near paid
  have mr : 40*mesh (radius (U n)^(-q)) ≤ r := by
    have up := mesh_pos ep
    linarith only [up,mul_le_mul_of_nonneg_right kp up.le,thin,dr]
  exact (T n).fit (dom n) rp (by linarith) er mr late early fit
    (good ω (fun h => clear (Or.inl h))) tiny
    (fun j hj t ht l => (near j hj t ht l).trans rd)

#print axioms fee_control

end Shadow

end
end KiwiLean.R404.Triangular.Drive
