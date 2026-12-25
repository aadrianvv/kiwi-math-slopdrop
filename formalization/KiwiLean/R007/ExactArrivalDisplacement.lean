import KiwiLean.R007.ExactAllLoadBound
import KiwiLean.R007.ExactMeshUniformOffset
/-! Genuine eight-dimensional limiting arrival record: the two
physical side deviations and the row/column tolerance-and-area triples.
An explicit seminorm controls *simultaneously* all Gaussian bridge
walls, including both conditioning shifts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
abbrev Arrival := ℝ×ℝ×(ℝ×ℝ×ℝ)×(ℝ×ℝ×ℝ)
def arrivalPin (b:ℝ)(q:Arrival)(s:Bool):ℝ:=
  if s then -((4*b)*q.2.1+(q.2.2.1.2.2+q.2.2.2.2.1))
  else -((4*b)*q.1+(q.2.2.1.2.1+q.2.2.2.2.2))
def arrivalWall {I:Type*}(t:I→ℝ)(q:Arrival)(i:Bool×Option I):ℝ:=
  limitGridOffset t q.2.2.1.1 q.2.2.2.1 (q.2.2.1.2.1-q.2.2.1.2.2) (q.2.2.2.2.1-q.2.2.2.2.2)
    q.1 q.2.1 i
def arrivalOsc (B:ℝ)(q q':Arrival):ℝ:=
  gridOsc B q.2.2.1.1 q.2.2.2.1 (q.2.2.1.2.1-q.2.2.1.2.2) (q.2.2.2.2.1-q.2.2.2.2.2) q.1 q.2.1
    q'.2.2.1.1 q'.2.2.2.1 (q'.2.2.1.2.1-q'.2.2.1.2.2) (q'.2.2.2.2.1-q'.2.2.2.2.2) q'.1 q'.2.1

def commonOsc {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ)(q q':Arrival):ℝ:=
  arrivalOsc B q q'+abs (allLoadBound p h B) *
   (|arrivalPin b q false-arrivalPin b q' false|/‖truePin p h false‖+
    |arrivalPin b q true-arrivalPin b q' true|/‖truePin p h true‖)
theorem commonOsc_cont {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ)(q':Arrival):Continuous (fun q=>commonOsc p h B q q'):=by
  unfold commonOsc arrivalOsc gridOsc arrivalPin; simp only[Bool.false_eq_true,ite_false,ite_true];fun_prop
@[simp] theorem commonOsc_self {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ)(q:Arrival):commonOsc p h B q q=0:=by
  simp [commonOsc,arrivalOsc,gridOsc]
theorem physical_shift_change {a b B:ℝ}(p:0<a)(h:a≤b)(bp:0≤B){I:Type*}(t:I→ℝ)(tc:∀i,|t i|≤B)
    (q q':Arrival)(j:Bool×Option I):
    let G:=truePin p h;let f:=criterion p h j.1 (meshWall t j.2).probe.load (meshWall t j.2).probe.cont
    |(arrivalWall t q j+pinShift G (arrivalPin b q) f)-(arrivalWall t q' j+pinShift G (arrivalPin b q') f)|≤
      commonOsc p h B q q':=by
  intro G f
  let δ:=fun s=>arrivalPin b q s-arrivalPin b q' s
  have E:pinShift G (arrivalPin b q) f-pinShift G (arrivalPin b q') f=pinShift G δ f:=by
    simp only[pinShift,δ];ring
  have A:|arrivalWall t q j-arrivalWall t q' j|≤arrivalOsc B q q':=all_grid_offset_change t bp tc .. 
  have F:‖f‖≤ abs (allLoadBound p h B) :=(all_late_loads_bounded p h bp t tc j.1 j.2).trans (le_abs_self _)
  have D:=two_charge_shift_cap G δ f
  have N:0≤|δ false|/‖G false‖+|δ true|/‖G true‖:=by positivity
  have H:|pinShift G δ f|≤ abs (allLoadBound p h B) *(|δ false|/‖G false‖+|δ true|/‖G true‖):=D.trans (mul_le_mul_of_nonneg_right F N)
  rw [show (arrivalWall t q j+pinShift G (arrivalPin b q) f)-(arrivalWall t q' j+pinShift G (arrivalPin b q') f)=
    (arrivalWall t q j-arrivalWall t q' j)+(pinShift G (arrivalPin b q) f-pinShift G (arrivalPin b q') f) by ring,E]
  exact (abs_add_le ..).trans (add_le_add A H)
#print axioms physical_shift_change
end KiwiLean.R007.BlockFourier.MacroBridge

