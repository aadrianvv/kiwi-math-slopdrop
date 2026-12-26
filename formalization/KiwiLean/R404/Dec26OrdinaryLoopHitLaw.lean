
import KiwiLean.R404.Dec26OrdinaryCountableLoops
import KiwiLean.R404.Dec26OrdinaryOrientedLoops

/-! Hit tests for any collection of parametrized loops, at any fixed
mesh, are measurable events of the original iid site field. Only a
countable union of finite edge-colour tests is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory unitInterval KiwiLean.R404.OrdinaryLoopMetric
open scoped unitInterval
variable {X : Type*}

def meshCurve (draw : Step → ℝ → X) (i : LoopIndex) : Curve I X :=
  portraits draw (i.1+1:ℤ) i.2.val

theorem allLoops_eq_selected (draw : Step → ℝ → X) (w : Config) :
    allLoops draw w = meshCurve draw '' {i : LoopIndex | allowed i w} := by
  ext L
  constructor
  · rintro ⟨p,a,c,rfl⟩
    let k := p.toNat-1
    have pos := c.positive
    have eq : (k + 1 : ℤ) = p := by dsimp [k];omega
    let i : LoopIndex := ⟨k, a, by rw [eq]; exact c.repeat_step⟩
    refine ⟨i,?_,?_⟩
    · change IsCycle (k+1:ℤ) w a
      rwa [eq]
    · change portraits draw (k+1:ℤ) a = _
      rw [eq]
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,_,h,rfl⟩

theorem mesh_hit_measurable (draw : Step → ℝ → X) (U : Set (Curve I X)) :
    MeasurableSet {w : Config | (allLoops draw w ∩ U).Nonempty} := by
  classical
  have eq : {w : Config | (allLoops draw w ∩ U).Nonempty} =
      ⋃ i : {i : LoopIndex // meshCurve draw i ∈ U}, {w | allowed i.1 w} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,allLoops_eq_selected]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hm⟩
      exact ⟨⟨i,hm⟩,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,⟨i.1,hi,rfl⟩,i.2⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => allowed_measurable i.1

#print axioms mesh_hit_measurable
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

