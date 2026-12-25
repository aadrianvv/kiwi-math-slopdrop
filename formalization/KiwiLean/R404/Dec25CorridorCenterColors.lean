import KiwiLean.R404.TriangularModel

/-! Exact iid weights of the finite vector used to paint all prescribed
squares. The empty set of marks is included. This is a finite marginal
of the original infinite Bernoulli configuration, not resampling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators

def centerFiber (A:Finset Site) (σ:A→Bool) : Set Config :=
  A.restrict ⁻¹' {σ}

theorem centerFiber_measurable (A:Finset Site) (σ:A→Bool) :
    MeasurableSet (centerFiber A σ) :=
  (show Measurable (A.restrict (π:=fun _ : Site=>Bool)) from
    Measurable.of_eval (fun i=>measurable_pi_apply i.val)) (measurableSet_singleton σ)

theorem centerFiber_weight (p:Set.Icc (0:ℝ) 1) (A:Finset Site) (σ:A→Bool):
    (siteLaw p).real (centerFiber A σ)=∏ i:A,if σ i then (p:ℝ) else 1-(p:ℝ) := by
  have mp : MeasurePreserving A.restrict (siteLaw p)
      (Measure.pi (fun _ : A => bernoulliMeasure true false p)) :=
    ⟨Measurable.of_eval (fun i=>measurable_pi_apply i.val), Measure.infinitePi_map_restrict _⟩
  rw [centerFiber,mp.measureReal_preimage (measurableSet_singleton σ).nullMeasurableSet,
    measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h:σ i
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)

theorem centerFiber_half (p:Set.Icc (0:ℝ) 1) (hp:(p:ℝ)=1/2) (A:Finset Site) (σ:A→Bool):
    (siteLaw p).real (centerFiber A σ)=(1/2:ℝ)^A.card:=by
  rw [centerFiber_weight,hp]
  norm_num
  simp [one_div]

#print axioms centerFiber_weight
#print axioms centerFiber_half
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
