import KiwiLean.R007.ExactPositiveFullKernel
import KiwiLean.R007.ExactDyadicLateMeshes
/-! An actual, everywhere-continuous, strictly positive candidate for
the TWO exact-size conditional acceptance price. Do not select a
different Gaussian law or a different subsequence for each low record. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
def allDyadicLabels:ℕ→Bool×Option DyadicCut:=Classical.choose (exists_surjective_nat (Bool×Option DyadicCut))
theorem allDyadicLabels_onto:Function.Surjective allDyadicLabels:=Classical.choose_spec (exists_surjective_nat _)
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
def actualLateKernel {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(q:Arrival):ℝ:=
  arrivalWeight a b q*arrivalAcceptance p h.le J (dyadicCutValue a b) allDyadicLabels q
theorem actual_late_kernel_continuous_pos {a b:ℝ}(p:0<a)(h:a<b)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P):
    Continuous (actualLateKernel p h J) ∧ ∀q,0<actualLateKernel p h J q:=by
  have B(x:DyadicCut):a≤dyadicCutValue a b x ∧ dyadicCutValue a b x≤b:=
    uniform_grid_mem h.le (pow_pos (by decide : 0<(2:ℕ)) x.1) x.2
  exact ⟨continuous_two_size_kernel p h (p.le.trans h.le) J law _ _ (fun x=>(B x).1)
           (fun x=>by rw[abs_of_nonneg (p.le.trans (B x).1)];exact (B x).2),
    fun q=>positive_two_size_kernel p h J law _ B _ q⟩
def actualCutValue {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(q:Arrival)(r:ℝ)
    (i:Bool×Option ℝ)(w:Ω):ℝ:=
  pinnedTest J (truePin p h) (fun j:Bool×Option ℝ=>criterion p h j.1
    (meshWall id j.2).probe.load (meshWall id j.2).probe.cont) (arrivalPin b q)
    (fun j=>arrivalWall id q j-r) w i
omit [IsProbabilityMeasure P] in
theorem physical_label_common {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(q:Arrival)(r:ℝ)
    {I T:Type}(t:I→ℝ)(lab:T→Bool×Option I)(i:T)(w:Ω):
    pinnedTest J (truePin p h) (fun j=>criterion p h (lab j).1
      (meshWall t (lab j).2).probe.load (meshWall t (lab j).2).probe.cont) (arrivalPin b q)
      (fun j=>arrivalWall t q (lab j)-r) w i =
    actualCutValue p h J q r (innerCutLabel t (lab i)) w:=by
  unfold pinnedTest actualCutValue
  rcases e:lab i with ⟨s,o⟩
  cases s <;> cases o <;> simp only[pinnedTest,e,innerCutLabel,Option.map_none,Option.map_some,arrivalWall,limitGridOffset,
    markOffset,meshWall,id_eq,Bool.false_eq_true,ite_false,ite_true]
omit [IsProbabilityMeasure P] in
theorem actual_cut_event_meas {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (q:Arrival)(r:ℝ)(i:Bool×Option ℝ):MeasurableSet {w|0≤actualCutValue p h J q r i w}:=by
  unfold actualCutValue pinnedTest
  exact measurableSet_le measurable_const ((Lp.stronglyMeasurable _).measurable.add_const _)
def finiteLateKernel {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(q:Arrival)(m:ℕ)(r:ℝ):ℝ:=
  arrivalWeight a b q*P.real {w|∀i:Bool×Option (Fin (2^m+1)),
    0≤actualCutValue p h.le J q r (innerCutLabel (uniformKnot a b (2^m)) i) w}
theorem canonical_finite_kernel_limit {a b:ℝ}(p:0<a)(h:a<b)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(q:Arrival):
    Tendsto (fun m=>finiteLateKernel p h J q m 0) atTop (𝓝 (actualLateKernel p h J q)):=by
  have H:=dyadic_cut_prices_exhaust (P:=P) a b (fun i=>{w|0≤actualCutValue p h.le J q 0 i w})
    (actual_cut_event_meas p h.le J q 0) allDyadicLabels allDyadicLabels_onto
  have E:{w|∀i, w∈{x|0≤actualCutValue p h.le J q 0 (innerCutLabel (dyadicCutValue a b) (allDyadicLabels i)) x}}=
        {w|∀i,0≤pinnedTest J (truePin p h.le)
          (fun i=>criterion p h.le (allDyadicLabels i).1 (meshWall (dyadicCutValue a b) (allDyadicLabels i).2).probe.load
              (meshWall (dyadicCutValue a b) (allDyadicLabels i).2).probe.cont)
          (arrivalPin b q) (fun i=>arrivalWall (dyadicCutValue a b) q (allDyadicLabels i)) w i}:=by
    ext w;apply forall_congr';intro i
    change 0≤actualCutValue p h.le J q 0 _ w ↔ _
    rw [←physical_label_common p h.le J q 0 (dyadicCutValue a b) allDyadicLabels i w]
    simp only [sub_zero]
  rw[E] at H
  exact tendsto_const_nhds.mul H
#print axioms actual_late_kernel_continuous_pos
#print axioms canonical_finite_kernel_limit
end KiwiLean.R007.BlockFourier.MacroBridge


