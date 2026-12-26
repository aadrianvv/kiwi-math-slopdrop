import KiwiLean.R007.ExactPhysicalSharedWall
/-! An actual strictly positive common Cameron–Martin coefficient for
the two *original* oriented comparison channels after BOTH charge
projections. Every finite grid has the same relative strip constant,
regardless of its size, even with singular covariance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal RealInnerProductSpace
variable {Ω I:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P][Fintype I][Nonempty I]
theorem true_two_area_uniform_strip {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (s:I→Bool)(F:I→ℝ→ℝ)(fc:∀i,Continuous (F i)){α:ℝ}(pa:0<α)(fl:∀i y,y∈Icc a b→α≤F i y)
    (z:Bool→ℝ)(d:I→ℝ)(c:ℝ){ε:ℝ}(ep:0≤ε)(R:ℝ):
    let G:=truePin p h.le;let f:=fun i=>criterion p h.le (s i) (F i) (fc i)
    let u:=freeWing (wing p h.le (fun _=>1) continuous_const);let κ:=‖u‖*(α/2)
    let value:=fun w=>⨅i,pinnedTest J G f z d w i
    let base:=projectedBase J (fun i=>removeCharges G (f i)) (fun i=>d i+pinShift G z (f i)) (unitFree u)
    0<κ ∧ P.real {w|abs (value w-c)≤ε}≤2*ε/κ ∧
       P {w|∀i,-R≤base w i}*(gaussianReal 0 1) (Ici (max 0 ((c+R)/κ))) ≤ P {w|c≤value w}:=by
  intro G f u κ value base
  obtain ⟨un,perp,lower⟩:=late_uniform_direction p h
  have up:0<‖u‖:=norm_pos_iff.mpr un
  have kp:0<κ:=mul_pos up (half_pos pa)
  refine ⟨kp,actual_scalar_wall J law (fun i=>removeCharges G (f i)) (fun i=>d i+pinShift G z (f i))
    (unitFree u) (norm_unitFree un) kp ?_ c ep R⟩
  intro i
  rw [unitFree_response _ _ un,intact_coefficient G (f i) u perp]
  apply mul_le_mul_of_nonneg_left _ up.le
  have D:=lower (F i) (fc i) α (fl i)
  cases E:s i;simpa only[f,criterion,E,Bool.false_eq_true,ite_false] using D.1;simpa only[f,criterion,E,ite_true] using D.2
#print axioms true_two_area_uniform_strip
end KiwiLean.R007.BlockFourier.MacroBridge

