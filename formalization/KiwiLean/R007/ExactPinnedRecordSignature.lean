import KiwiLean.R007.ExactPinnedRecordProfile
import KiwiLean.R007.ExactGaussianBridgeSlice
/-! Full finite-dimensional probability bridge from the actual
lattice area to a prescribed-charge four-wing isonormal profile.
This uses arbitrary simultaneous continuous wing probes, including
count, area and every finite mesh of row or column cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
theorem affine_record_signature {a b:ℝ}(ap:0<a)(ab:a<b){Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {j:ℕ}(s:Bool)(z:Bool→ℝ)(F:Fin j→WingProfile)(t:RecordSpace j):
    let H:=weightedProfile F t
    let V:=physicalResidual ap ab.le s;let D:=physicalShift ap ab.le s z
    (∫w,phase ⟪affineRecord J (fun i=>V (F i)) (fun i=>D (F i)) w,t⟫ ∂P)=
       conditionalSignature (areaCoeff a b) (crossCoeff a b H.1 H.2) (markCoeff a b H.1 H.2) (-z s):=by
  intro H V D
  have E:V H=∑i,t i • V (F i):=by simp [H,weightedProfile]
  have B:D H=∑i,t i * D (F i):=by simp [H,weightedProfile]
  calc _ = ∫w,phase (J (V H) w+D H) ∂P:=by
          apply integral_congr_ae;filter_upwards [affineRecord_linear_test J (fun i=>V (F i)) (fun i=>D (F i)) t] with w hw
          rw [hw,E,B]
       _ = _ :=by
          change (∫w,phase (J (removeCharges (truePin ap ab.le) (asWingLoads ap ab.le s H)) w+
            pinValue (truePin ap ab.le) z (asWingLoads ap ab.le s H)) ∂P)=_
          rw [show pinValue (truePin ap ab.le) z (asWingLoads ap ab.le s H)=_ from pinValue_apply ..]
          exact single_shape_isonormal_slice ap ab s J law H.1 H.2 H.1.continuous H.2.continuous z


#print axioms affine_record_signature
end KiwiLean.R007.BlockFourier.MacroBridge
