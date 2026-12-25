import KiwiLean.R007.OrdinaryPhysicalJointBill
/-! An additional Gaussian channel may be used inside the original finite-wing
sampler. Its supremum price can be added on the SAME retained probability space:
no conditional independence of the sampler errors is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real

theorem triple_grid_allowance (m k:ℕ)(r w:ℝ):
    gridCutAllowance m r (3*w) k=3*gridCutAllowance m r w k:=by
  unfold gridCutAllowance;ring

theorem rotated_integer_union_price {Ω:Type*}[MeasurableSpace Ω](Q:Measure Ω)[IsFiniteMeasure Q]
    {m:ℕ}{r w:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(wp:0≤w)
    (v own aux:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ):
    let B:=fun k=>gridCutAllowance m r w k
    Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r (3*w)) (fun k z=>v k z/2) U)≤
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*B k<abs (v k z-sqrt 2*(own k z+aux k z))/sqrt k}+
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*B k<abs (own k z-sqrt (2*(k:ℝ))*U (k:ℝ) z)/sqrt k}+
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 4*B k<abs (aux k z)/sqrt k}:=by
  intro B
  let full:=fun k z=>own k z+aux k z
  let H:Set Ω:={z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*B k<abs (own k z-sqrt (2*(k:ℝ))*U (k:ℝ) z)/sqrt k}
  let A:Set Ω:={z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 4*B k<abs (aux k z)/sqrt k}
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have den:0<1-(1/sqrt 2)/r:=sub_pos.mpr ((div_lt_one rp).mpr ar)
  have b0(k:ℕ):0≤B k:=by dsimp only [B,gridCutAllowance];positivity
  have base:=original_integer_joint_bill (m:=m) Q ar r1 (mul_nonneg (by norm_num:0≤(3:ℝ)) wp) v full U
  apply base.trans
  rw [add_assoc]
  apply add_le_add
  · apply measureReal_mono _ (measure_ne_top Q _)
    rintro z ⟨k,p,kb,h⟩
    rw [triple_grid_allowance] at h
    exact ⟨k,p,kb,lt_of_le_of_lt (by dsimp only [B] at *;linarith only [b0 k]) h⟩
  · change Q.real _≤Q.real H+Q.real A
    apply (measureReal_mono (s₂:=H∪A) ?_ (measure_ne_top Q _)).trans (measureReal_union_le ..)
    rintro z ⟨k,p,kb,h⟩
    rw [triple_grid_allowance] at h
    by_cases o:2*B k<abs (own k z-sqrt (2*(k:ℝ))*U (k:ℝ) z)/sqrt k
    · exact Or.inl ⟨k,p,kb,o⟩
    · by_cases a:4*B k<abs (aux k z)/sqrt k
      · exact Or.inr ⟨k,p,kb,a⟩
      · let Z:=sqrt (2*(k:ℝ))*U (k:ℝ) z
        have eq:full k z-Z=(own k z-Z)+aux k z:=by dsimp only [full];ring
        have T:=div_le_div_of_nonneg_right (abs_add_le (own k z-Z) (aux k z)) (sqrt_nonneg (k:ℝ))
        rw [←eq,add_div] at T
        change 2*(3*B k)<abs (full k z-Z)/sqrt k at h
        change ¬2*B k<abs (own k z-Z)/sqrt k at o
        exact False.elim (by linarith only [h,T,not_lt.mp o,not_lt.mp a])
#print axioms rotated_integer_union_price
end KiwiLean.R007.Gaussian
