import KiwiLean.R404.Dec23ActualGuardMoments
/-! Dividing by the exact physical root-cell area does not lose the
second-moment gain: it leaves the positive exponent 2d-2=43/24.
The bound is independent of every finer terminal cutoff and of Λ once
a local ordinary one-arm power has been supplied. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

theorem normalized_guard_price (p:Set.Icc (0:ℝ) 1)(o:Site){n:ℕ}(np:0<n){R β K:ℝ}
    (rp:0<R)(size:(n:ℝ)≤β*R)(K0:0≤K)
    (arms:∀x:Site,∀L:ℕ,0<L→L≤3*n→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (B:Set Site)(sep:∀z∈reservoirCore o n,∀y∈B,3*n≤latticeDist z y):
    let I:=reservoirCore o n
    R^2/(I.card:ℝ)*(∫w,(R^(-volumeExponent)*spanRootCount I B w)^2 ∂siteLaw p)
      ≤ (400*coreSecondConstant K)*β^(2*volumeExponent-2):=by
  intro I
  let d:=volumeExponent
  let t:ℝ:=n
  let i:ℝ:=I.card
  have tp:0<t:=Nat.cast_pos.mpr np
  have cp:(t/20)^2≤ i:=reservoirCore_card_lower _ _
  have ip:0< i:=(sq_pos_of_pos (div_pos tp (by norm_num))).trans_le cp
  have kp:0≤R^(-volumeExponent):=Real.rpow_nonneg rp.le _
  have price:=(true_guard_second_moment p o np kp K0 arms B sep).2
  have pwr:0≤2*d-2:=by norm_num [d,volumeExponent]
  have mag:t/R≤β:=(div_le_iff₀ rp).mpr size
  have inv:R^(-d)*t^d=(t/R)^d:=by rw [Real.div_rpow tp.le rp.le,Real.rpow_neg rp.le,div_eq_mul_inv,mul_comm]
  have sq:((t/R)^d)^2=(t/R)^2*(t/R)^(2*d-2):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (div_pos tp rp).le,←Real.rpow_two (t/R),←Real.rpow_add (div_pos tp rp)]
    congr 1;ring
  have unit:(R^2/i)*(t/R)^2≤400:=by
    rw [div_pow,div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos ip (sq_pos_of_pos rp))).mpr
    have a:t^2≤400*i:=by linarith only [cp]
    calc R^2*t^2≤R^2*(400*i):=mul_le_mul_of_nonneg_left a (sq_nonneg _)
         _=400*(i*R^2):=by ring
  calc _≤(R^2/i)*(coreSecondConstant K*(R^(-d)*t^d)^2):=
          mul_le_mul_of_nonneg_left price (div_nonneg (sq_nonneg _) ip.le)
       _=coreSecondConstant K*((R^2/i)*(t/R)^2)*(t/R)^(2*d-2):=by rw [inv,sq];ring
       _≤coreSecondConstant K*400*β^(2*d-2):=mul_le_mul
          (mul_le_mul_of_nonneg_left unit (coreSecondConstant_pos K).le)
          (Real.rpow_le_rpow (div_pos tp rp).le mag pwr)
          (Real.rpow_nonneg (div_pos tp rp).le _) (mul_nonneg (coreSecondConstant_pos K).le (by norm_num))
       _=_:=by ring

#print axioms normalized_guard_price
end KiwiLean.R404.Triangular.RecordCross
end
