import KiwiLean.R404.PivotalGapBound
import KiwiLean.R398.KSMarkedCardy

/-! # A comparison with disk arms at smaller radii

An upper bound with a given constant on small disks gives an
arbitrarily small multiple of the same constant for marked pivotals.
At a collision the extra power controls the correction term. At
other marks use the comparison down to a fixed starting window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem upper_barrier {δ : ℝ} (dp : 0 < δ) {Q : Quad} (marked : MarkedQuad Q)
    (one : 1 ≤ radius Q.sites) :
    barrier δ 1 Q ≤ radius Q.sites ^ (-(5/4:ℝ)) * 3 := by
  have rp := radius_pos marked
  have apart := marked_apart marked
  have hi : decay δ Q ≤ 1 := by
    rw [decay_eq rp]
    simpa using rpow_le_rpow_of_exponent_le one (neg_nonpos.mpr dp.le)
  have dn : 0 ≤ decay δ Q := (exp_pos _).le
  have nn := mul_nonneg (show 0 ≤ factor δ by unfold factor;positivity)
    (mass_pos 1 Q.offsets).le
  have co : correction δ Q.offsets ≤ 2 := by
    unfold correction
    linarith only [nn,mass_le_one apart (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [barrier,testWeight,one_mul,decay_eq rp (5/4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mass_le_one apart zero_le_one,mul_le_mul_of_nonneg_left co dn,hi]

def diskCap (C M : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ C → Clock.weight (Clock.diskExit r) ≤ M * r^(-(5/4:ℝ))

theorem pivotal_small (charts : DomainCharts) {ε : ℝ} (ep : 0 < ε) :
    ∃ N L : ℝ, 1 ≤ N ∧ 0 < L ∧ ∀ C M : ℝ, L ≤ M → diskCap (C/1000000000) M →
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → radius Q.sites ≤ C →
        price Q ≤ ε*M*radius Q.sites ^ (-(5/4:ℝ)) := by
  obtain ⟨q,qp,start⟩ := estimates charts markedCardy
  obtain ⟨κ,K,kp,Kp,power⟩ := narrow_power qp
  let δ := min (q/4) (min (κ/2) 1)
  have dp : 0 < δ := lt_min (by positivity) (lt_min (half_pos kp) zero_lt_one)
  have dq : 3*δ < q := by linarith only [qp,show δ ≤ q/4 from min_le_left _ _]
  have dk : δ < κ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self kp)
  have d1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have base : 0 < ε/3 := by positivity
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (power.and
    (powers (a := K*(1000000000:ℝ)^(5/4:ℝ)) (neg_lt_neg dk) base))
  obtain ⟨N,ok,nt⟩ := ((start δ dp dq d1).and (eventually_ge_atTop T)).exists
  have one := ok.start.one
  have np := zero_lt_one.trans_le one
  let L := (2*N)^(5/4+δ)/(ε/3)
  have lp : 0 < L := by unfold L;positivity
  refine ⟨N,L,one,lp,?_⟩
  intro C M lm cap Q marked large top
  have mp := lp.trans_le lm
  have startM : (2*N)^(5/4+δ) ≤ ε/3*M := by
    rw [mul_comm (ε/3)];exact (div_le_iff₀ base).mp lm
  have narrow : narrow_price N C q δ (ε/3*M) := by
    intro W mw big bound _ bad
    let R := radius W.sites
    have rp : 0 < R := radius_pos mw
    obtain ⟨narrow,small⟩ := fromT R (by unfold R;linarith only [nt,np,big])
    have cut := cap (R/1000000000) (by positivity)
      (div_le_div_of_nonneg_right bound (by norm_num))
    rw [rpow_neg (by positivity : 0 ≤ R/1000000000),div_rpow rp.le (by norm_num),
      inv_div] at cut
    calc
      price W ≤ K * Clock.weight (Clock.diskExit (R/1000000000)) * R^(-κ) :=
        narrow W mw rfl bad
      _ ≤ K * (M*((1000000000:ℝ)^(5/4:ℝ) / R^(5/4:ℝ))) * R^(-κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cut Kp.le) (by positivity)
      _ = M*R^(-(5/4:ℝ)) * (K*(1000000000:ℝ)^(5/4:ℝ) * R^(-κ)) := by
        rw [rpow_neg rp.le (5/4)];ring
      _ ≤ M*R^(-(5/4:ℝ)) * (ε/3 * R^(-δ)) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = ε/3*M*radius W.sites ^ (-(5/4+δ)) := by
        change _ = ε/3*M*R^(-(5/4+δ))
        rw [neg_add,rpow_add rp];ring
  refine (ok.upper C _ startM narrow Q marked large top).trans ?_
  refine (mul_le_mul_of_nonneg_left (upper_barrier dp marked (one.trans large))
    (mul_pos base mp).le).trans_eq ?_
  ring

#print axioms pivotal_small
end KiwiLean.R404.Triangular.PivotalAngle
