import KiwiLean.R033.SecondSignLaw
import KiwiLean.R033.FourWallRatio

/-! The two negative-argument tests have half the logarithmic
probability of the four independent reference tests. This identity
also handles intersections, by using the pointwise minimum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def secondWall (F : FBM (1/2)) (h : ℕ) (f : ℝ → ℝ) :=
  let A := physicalSecondSign F h (escapeWindow h) f
  endsEvent A A

theorem second_wall_square (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) (f : ℝ → ℝ) (cf : Continuous f) :
    let V := Measure.pi fun _ : Fin 3 => W
    V.real (secondWall F h f)^2 = V.real (physicalWall F h (escapeWindow h) f) := by
  intro V
  let Q := clipBrownWindow F (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h))
  obtain ⟨P,law⟩ := physical_common_wall_law F W ind noise h
  let A := physicalSecondSign F h (escapeWindow h) f
  have ma : MeasurableSet A := physical_second_sign_meas F h _ isCompact_Icc
    (escapeWindow_nonempty h) cf
  have eq : V.real (secondWall F h f) = W.real A ^ 2 := by
    have e := (first_two_of_three W).measure_preimage (ma.prod ma).nullMeasurableSet
    rw [Measure.prod_prod] at e
    rw [pow_two,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal e
  have same : P.μ.real (below P.X (escapeWindow h) f) = Q.μ.real (below Q.X (escapeWindow h) f) := by
    let B := terminalTest (log 2) (log ((h:ℝ)+2)) f
    have mb : MeasurableSet B := terminalTest_meas ..
    have E := congrArg (fun μ : Measure C(ℝ,ℝ) => μ B) (P.path_law_unique Q)
    simp only [Measure.map_apply P.path_meas mb,Measure.map_apply Q.path_meas mb] at E
    exact congrArg ENNReal.toReal E
  rw [eq,(law _ (escapeWindow_nonempty h) f cf).2,same,←pow_mul]
  unfold A
  rw [second_sign_law F W ind noise h f cf]

theorem symmetricSecond_square (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) (L η : ℝ) :
    let V := Measure.pi fun _ : Fin 3 => W
    V.real (symmetricSecondEvent F h L η)^2 = V.real (symmetricFourEvent F h L η) :=
  second_wall_square F W ind noise h (forwardBarrier h L η) (by unfold forwardBarrier; fun_prop)

theorem second_wall_loss (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) (f : ℝ → ℝ) (cf : Continuous f) (L η : ℝ) :
    let V := Measure.pi fun _ : Fin 3 => W
    V.real (secondWall F h f \ symmetricSecondEvent F h L η)^2 ≤
      V.real (physicalWall F h (escapeWindow h) f \ symmetricFourEvent F h L η) := by
  intro V
  let A := secondWall F h f
  let B := symmetricSecondEvent F h L η
  let U := physicalWall F h (escapeWindow h) f
  let Y := symmetricFourEvent F h L η
  let g := fun t => min (f t) (forwardBarrier h L η t)
  have both : secondWall F h g = A ∩ B := by
    simp only [secondWall,A,B,symmetricSecondEvent,secondPhysicalEvent,endsEvent,physicalSecondSign,
      g,le_min_iff,forall_and]
    ext z
    simp only [Set.mem_ofPred_eq,mem_inter_iff]
    tauto
  have both4 : physicalWall F h (escapeWindow h) g = U ∩ Y := by
    ext z
    constructor
    · intro hz
      exact ⟨fun i t ht => (le_min_iff.mp (hz i t ht)).1,
        fun i t ht => (le_min_iff.mp (hz i t ht)).2⟩
    exact fun hz i t ht => le_min (hz.1 i t ht) (hz.2 i t ht)
  have e := second_wall_square F W ind noise h g (cf.min (by unfold forwardBarrier; fun_prop))
  dsimp only at e
  rw [both,both4] at e
  have eu : V.real A ^ 2 = V.real U := second_wall_square F W ind noise h f cf
  have l : V.real (A \ B) + V.real (A ∩ B) = V.real A :=
    measureReal_sdiff_add_inter (s:=A) (symmetricSecond_meas ..)
  have r : V.real (U \ Y) + V.real (U ∩ Y) = V.real U :=
    measureReal_sdiff_add_inter (s:=U) (symmetricFour_meas ..)
  change V.real (A \ B)^2 ≤ V.real (U \ Y)
  rw [←l] at eu
  nlinarith only [eu,e,r,show 0 ≤ V.real (A \ B) * V.real (A ∩ B) from
    mul_nonneg measureReal_nonneg measureReal_nonneg]

#print axioms second_wall_square
#print axioms symmetricSecond_square
#print axioms second_wall_loss
end KiwiLean.R033
