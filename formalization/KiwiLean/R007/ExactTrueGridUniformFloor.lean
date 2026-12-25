import KiwiLean.R007.ExactSixMarkPairedGrid
import KiwiLean.R007.ExactCofinalCommonFieldGrid
import KiwiLean.R007.ExactPositiveFullKernel
/-! An actual limit of a pair of finite lattice prices on any mesh
has a common strictly positive lower bound, even after imposing a
strict unit inward margin. The bound depends on the limiting six
low marks and two side deviations, never on the number of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {a:ℝ}{size:ℕ→ℕ}
def arrival (S:SharedIncoming a size):Arrival:=(S.u,S.z,S.A,S.B)
theorem realized_grid_identity (p:0<a)(h:a<SideCLT.b)(S:SharedIncoming a size)(sc:Tendsto size atTop atTop)
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {I:Type}{j:ℕ}[Nonempty (Fin j)](t:I→ℝ)(lab:Fin j→Bool×Option I)(r:ℝ):
    fixedTwoGridRate a t lab S.u S.z S.A S.B r=
    arrivalWeight a SideCLT.b S.arrival*P.real {w|∀i,0≤pinnedTest J (truePin p h.le)
      (fun i=>criterion p h.le (lab i).1 (meshWall t (lab i).2).probe.load (meshWall t (lab i).2).probe.cont)
      (arrivalPin SideCLT.b S.arrival) (fun i=>arrivalWall t S.arrival (lab i)-r) w i}:=by
  have E:=CofinalIncoming.cofinal_shared_grid_mass sc p h S.leftRec S.rightRec J law
    (arrivalPin SideCLT.b S.arrival) rfl rfl (fun i=>(lab i).1)
    (fun i=>probeCM (meshWall t (lab i).2).probe) (fun i=>arrivalWall t S.arrival (lab i)-r)
  let ξ:=(4*SideCLT.b)*S.u+(S.A.2.1+S.B.2.2)
  let ψ:=(4*SideCLT.b)*S.z+(S.A.2.2+S.B.2.1)
  let D:=fun t:ℝ=>areaDensity (areaCoeff a SideCLT.b) t
  have W:arrivalWeight a SideCLT.b S.arrival=D ξ*D ψ:=by simp [arrivalWeight,arrivalPin,arrival,D,ξ,ψ]
  rw[W]
  exact congrArg (fun c:ℝ=>(D ξ*D ψ)*c) E

def gridFloor (p:0<a)(h:a<SideCLT.b)(S:SharedIncoming a size)(r:ℝ):ℝ:=
  arrivalWeight a SideCLT.b S.arrival*
    (positiveGridFloor p h.le (commonOsc p h.le SideCLT.b S.arrival 0+r)).toReal
theorem grid_floor_pos (p:0<a)(h:a<SideCLT.b)(S:SharedIncoming a size)(r:ℝ):
    0<gridFloor p h S r:=by
  apply mul_pos (arrival_weight_pos p h _)
  apply ENNReal.toReal_pos (positive_grid_floor_pos p h.le _).ne'
  unfold positiveGridFloor
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (gaussianReal 0 1) _)
theorem true_grid_uniform_floor (p:0<a)(h:a<SideCLT.b)(S:SharedIncoming a size)(sc:Tendsto size atTop atTop)
    {I:Type}{j:ℕ}[Nonempty (Fin j)](t:I→ℝ)(win:∀i,a≤t i ∧ t i≤SideCLT.b)(lab:Fin j→Bool×Option I)(r:ℝ):
    gridFloor p h S r≤fixedTwoGridRate a t lab S.u S.z S.A S.B r:=by
  obtain ⟨Ω,ms,P,pr,J,law⟩:=KiwiLean.P4a.Isonormal.exists_family (FourWing a SideCLT.b)
  rw [realized_grid_identity p h S sc J law]
  apply mul_le_mul_of_nonneg_left _ (arrival_weight_pos p h _).le
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply positive_arbitrary_grid p h J law t win lab _ _ _
  intro i
  have tw(k):|t k|≤SideCLT.b:=by rw [abs_of_nonneg (p.le.trans (win k).1)];exact (win k).2
  have Q:=physical_shift_change p h.le (p.le.trans h.le) t tw S.arrival 0 (lab i)
  have Z:arrivalWall t (0:Arrival) (lab i)+pinShift (truePin p h.le) (arrivalPin SideCLT.b 0)
      (criterion p h.le (lab i).1 (meshWall t (lab i).2).probe.load (meshWall t (lab i).2).probe.cont)=0:=by
    obtain ⟨b,z⟩:=lab i;cases b <;> cases z <;> simp [arrivalWall,arrivalPin,limitGridOffset,markOffset,pinShift]
  dsimp only at Q
  rw [Z,sub_zero] at Q
  linarith only[(abs_le.mp Q).1]
#print axioms true_grid_uniform_floor
end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming

