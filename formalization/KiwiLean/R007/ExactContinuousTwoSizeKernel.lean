import KiwiLean.R007.ExactPinnedCountableStability
import KiwiLean.R007.ExactArrivalDisplacement
import KiwiLean.R007.ExactConditionedTerminalCF
/-! The limiting probability of *all* two-area pinned comparison tests
is continuous in the two side deviations and six early observations.
No nullity assumption per input and no finite-grid cardinality factor
is used; the same bound works on a dense countable curve grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
def arrivalAcceptance {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    {I:Type}(t:I→ℝ)(j:ℕ→Bool×Option I)(q:Arrival):ℝ:=
  P.real {w|∀i,0≤pinnedTest J (truePin p h)
    (fun i=>criterion p h (j i).1 (meshWall t (j i).2).probe.load (meshWall t (j i).2).probe.cont)
    (arrivalPin b q) (fun i=>arrivalWall t q (j i)) w i}

theorem continuous_arrival_acceptance {a b B:ℝ}(p:0<a)(h:a<b)(bp:0≤B)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {I:Type}(t:I→ℝ)(j:ℕ→Bool×Option I)(ta:∀i,a≤t i)(tc:∀i,|t i|≤B):
    Continuous (arrivalAcceptance p h.le J t j):=by
  let α:=min 1 a
  have ap:0<α:=lt_min zero_lt_one p
  let κ:=‖freeWing (wing p h.le (fun _=>1) continuous_const)‖*(α/2)
  have lower(i:ℕ)(v:ℝ)(hv:v∈Icc a b):α≤(meshWall t (j i).2).probe.load v:=by
    apply (meshWall t (j i).2).lower _ hv.1
    rcases E:(j i).2 with _|k
    · simp [meshWall,LateWall.admissible]
    · simpa only[meshWall,LateWall.admissible] using ta k
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  have C:Tendsto (fun q' => 2*commonOsc p h.le B q' q /κ) (𝓝 q) (𝓝 0):=by
    have H:Continuous (fun q' => 2*commonOsc p h.le B q' q /κ):=(continuous_const.mul (commonOsc_cont p h.le B q)).div_const κ
    simpa only[commonOsc_self,mul_zero,zero_div] using H.tendsto q
  apply squeeze_zero (fun q'=>dist_nonneg) _ C
  intro q'
  let ε:=commonOsc p h.le B q' q
  have en:0≤ε:=(abs_nonneg _).trans (physical_shift_change p h.le bp t tc q' q (j 0))
  rw [Real.dist_eq]
  exact countable_two_area_wall_stability p h J law (fun i=>(j i).1) (fun i=>(meshWall t (j i).2).probe.load)
     (fun i=>(meshWall t (j i).2).probe.cont) ap lower (arrivalPin b q') (arrivalPin b q)
     (fun i=>arrivalWall t q' (j i)) (fun i=>arrivalWall t q (j i)) en (fun i=>physical_shift_change p h.le bp t tc q' q (j i))

def arrivalWeight (a b:ℝ)(q:Arrival):ℝ:=areaDensity (areaCoeff a b) (-arrivalPin b q false)*
  areaDensity (areaCoeff a b) (-arrivalPin b q true)
theorem continuous_arrival_weight (a b:ℝ):Continuous (arrivalWeight a b):=by
  unfold arrivalWeight areaDensity arrivalPin;simp only[Bool.false_eq_true,ite_false,ite_true];fun_prop
theorem arrival_weight_pos {a b:ℝ}(p:0<a)(h:a<b)(q:Arrival):0<arrivalWeight a b q:=by
  apply mul_pos <;> apply density_pos <;> exact areaCoeff_pos p h

theorem continuous_two_size_kernel {a b B:ℝ}(p:0<a)(h:a<b)(bp:0≤B)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    {I:Type}(t:I→ℝ)(j:ℕ→Bool×Option I)(ta:∀i,a≤t i)(tc:∀i,|t i|≤B):
    Continuous (fun q=>arrivalWeight a b q*arrivalAcceptance p h.le J t j q):=
  (continuous_arrival_weight a b).mul (continuous_arrival_acceptance p h bp J law t j ta tc)
#print axioms continuous_two_size_kernel
end KiwiLean.R007.BlockFourier.MacroBridge

