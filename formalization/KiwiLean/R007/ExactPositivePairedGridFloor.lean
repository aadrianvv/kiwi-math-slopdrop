import KiwiLean.R007.ExactTwoCurveHalfMass
import KiwiLean.R007.ExactGenuineUniformStrip
import KiwiLean.R007.ExactScoreMeshProbe
/-! An explicitly positive, grid-independent genuine lower bound for
the limiting two-size conditional Gaussian comparison probability.
Both shape charges and all row/reverse-column inequalities are kept.
It is uniform on every bounded set of deterministic pinned offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω I:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P][Fintype I][Nonempty I]
def positiveGridFloor {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (1/2:ℝ)*(gaussianReal 0 1) (Ici (max 0 ((curveRadius p h+B)/
    (‖freeWing (wing p h (fun _=>1) continuous_const)‖*(min 1 a/2)))))
theorem positive_grid_floor_pos {a b:ℝ}(p:0<a)(h:a≤b)(B:ℝ):0<positiveGridFloor p h B:=by
  unfold positiveGridFloor
  apply ENNReal.mul_pos_iff.mpr;refine ⟨ENNReal.ofReal_pos.mpr (by norm_num),?_⟩
  apply pos_iff_ne_zero.mpr;intro H
  have V:=gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero H
  simp at V

theorem positive_true_paired_grid {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (N:ℕ)(t:ℕ→ℝ)(st:t 0=a)(en:t N=b)(sd:∀i<N,t i≤t (i+1))(ta:∀i≤N,a≤t i)
    (lab:I→Bool×Option (Fin (N+1)))(z:Bool→ℝ)(d:I→ℝ)(B:ℝ):
    let G:=truePin p h.le;let T:=fun i:Fin (N+1)=>t i
    let W:=fun i=>(meshWall T (lab i).2).probe
    let f:=fun i=>criterion p h.le (lab i).1 (W i).load (W i).cont
    (∀i,-B≤d i+pinShift G z (f i))→
    positiveGridFloor p h.le B≤P {w|∀i,0≤pinnedTest J G f z d w i}:=by
  intro G T W f floor
  let R:=curveRadius p h.le+B
  let u:=freeWing (wing p h.le (fun _=>1) continuous_const)
  let A:=fun w=>∀i,-R≤projectedBase J (fun i=>removeCharges G (f i)) (fun i=>d i+pinShift G z (f i)) (unitFree u) w i
  have Fe:(fun i=>sortedLoad p h.le N t (lab i))=f:=by
    funext i;cases E:(lab i).2 <;> simp only[f,W,T,sortedLoad,E,meshWall,LateWall.probe,LateProbe.load,criterion,signedWing,flatWing,trueCutWing]
  have half:ENNReal.ofReal (1/2:ℝ)≤P {w|A w}:=by
    have H:=actual_two_curve_base_floor p h.le J N t st en sd lab z d B (unitFree u)
    have fp(i:I):sortedLoad p h.le N t (lab i)=f i:=congrFun Fe i
    dsimp only at H;simp only[fp] at H;specialize H floor
    change ENNReal.ofReal (1/2:ℝ)≤P ({w|A w})
    rw [←ENNReal.ofReal_toReal (measure_ne_top P ({w|A w}))]
    exact ENNReal.ofReal_le_ofReal H
  have lower(i:I)(y:ℝ)(hy:y∈Icc a b):(min 1 a)≤(W i).load y:=by
    apply (meshWall T (lab i).2).lower _ hy.1
    rcases E:(lab i).2 with _|k
    · simp [meshWall,LateWall.admissible]
    · simpa only[meshWall,LateWall.admissible] using ta k.val (Nat.lt_succ_iff.mp k.isLt)
  have H:=(true_two_area_uniform_strip p h J law (fun i=>(lab i).1) (fun i=>(W i).load)
    (fun i=>(W i).cont) (lt_min zero_lt_one p) lower z d 0 (le_refl 0) R).2.2
  simp only [zero_add] at H
  unfold positiveGridFloor
  apply (mul_le_mul' half le_rfl).trans
  apply H.trans;apply measure_mono;intro w hw i
  have bd:BddBelow (range (fun i=>pinnedTest J G f z d w i)):=(Set.finite_range _).bddBelow
  exact hw.trans (ciInf_le bd i)
#print axioms positive_true_paired_grid
end KiwiLean.R007.BlockFourier.MacroBridge
