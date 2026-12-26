import KiwiLean.R007.ExactPositiveArbitraryGrid
import KiwiLean.R007.ExactContinuousTwoSizeKernel
/-! Genuine strict positivity of the full two-size pinned Gaussian
kernel, with BOTH centered exact-area inputs and every countably
monitored late comparison. One common Gaussian displacement costs
a strictly positive factor independent of the number of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
theorem positive_arrival_acceptance {a b:ℝ}(p:0<a)(h:a<b)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {I:Type}(t:I→ℝ)(win:∀i,a≤t i ∧ t i≤b)(lab:ℕ→Bool×Option I)(q:Arrival):
    0<arrivalAcceptance p h.le J t lab q:=by
  let G:=truePin p h.le
  let f:=fun i:ℕ=>criterion p h.le (lab i).1 (meshWall t (lab i).2).probe.load (meshWall t (lab i).2).probe.cont
  let z:=arrivalPin b q;let d:=fun i=>arrivalWall t q (lab i)
  let A:=fun i:ℕ=>{w:Ω|0≤pinnedTest J G f z d w i}
  let B:=commonOsc p h.le b q 0
  have tc(i):|t i|≤b:=by rw [abs_of_nonneg (p.le.trans (win i).1)];exact (win i).2
  have zero(j:Bool×Option I):
      arrivalWall t (0:Arrival) j+pinShift G (arrivalPin b 0)
      (criterion p h.le j.1 (meshWall t j.2).probe.load (meshWall t j.2).probe.cont)=0:=by
    rcases j with ⟨s,v⟩;cases s <;> cases v <;> simp [arrivalWall,arrivalPin,limitGridOffset,markOffset,pinShift]
  have lower(i):-B≤d i+pinShift G z (f i):=by
    have H:=physical_shift_change p h.le (p.le.trans h.le) t tc q 0 (lab i)
    dsimp only at H;rw [zero,sub_zero] at H
    exact (abs_le.mp H).1
  have me(i:ℕ):MeasurableSet (A i):=measurableSet_le measurable_const
    ((Lp.stronglyMeasurable (J (removeCharges G (f i)))).measurable.add_const _)
  have FL:positiveGridFloor p h.le B≠⊤:=by
    unfold positiveGridFloor
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (gaussianReal 0 1) _)
  apply (ENNReal.toReal_pos (positive_grid_floor_pos p h.le B).ne' FL).trans_le
  apply ge_of_tendsto (finite_walls_exhaust (P:=P) A me)
  filter_upwards with n
  exact ENNReal.toReal_mono (measure_ne_top P _) (positive_arbitrary_grid p h J law t win
    (fun i:Fin (n+1)=>lab i) z (fun i=>d i) B (fun i=>lower i))
theorem positive_two_size_kernel {a b:ℝ}(p:0<a)(h:a<b)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {I:Type}(t:I→ℝ)(win:∀i,a≤t i ∧ t i≤b)(lab:ℕ→Bool×Option I)(q:Arrival):
    0<arrivalWeight a b q*arrivalAcceptance p h.le J t lab q:=
  mul_pos (arrival_weight_pos p h q) (positive_arrival_acceptance p h J law t win lab q)
#print axioms positive_two_size_kernel
end KiwiLean.R007.BlockFourier.MacroBridge
