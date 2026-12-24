import KiwiLean.R404.Dec24GPSLatticeMosaic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A precise averaging interface for the *actual* lattice-site
marginals in a moving board. There is no continuum-density-to-lattice
count assumption: the normalized sum is exactly the integral of a
measurable step density, including floor cells on the boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Finset
open scoped ENNReal Topology BigOperators Classical

def areaStep (R:ℝ) (W:Finset Site) (g:Site→ℝ) (u:ℝ×ℝ) :=
  ∑ z∈W,(latticeCoordinateCell R z).indicator (fun _=>g z) u

theorem areaStep_floor {R:ℝ} (rp:0<R) (W:Finset Site) (g:Site→ℝ) (u:ℝ×ℝ) :
    areaStep R W g u=if latticeFloorSite R u∈W then g (latticeFloorSite R u) else 0 := by
  let z:=latticeFloorSite R u
  by_cases hit:z∈W
  · rw [ite_eq_left hit]
    unfold areaStep
    rw [Finset.sum_eq_single z,Set.indicator_of_mem ((mem_latticeCoordinateCell_iff rp z u).mpr rfl)]
    · intro v _ diff
      exact Set.indicator_of_notMem (fun hv=>diff ((mem_latticeCoordinateCell_iff rp v u).mp hv).symm) _
    · exact fun hz=>False.elim (hz hit)
  · rw [ite_eq_right hit]
    unfold areaStep
    apply Finset.sum_eq_zero
    intro v hv
    exact Set.indicator_of_notMem (fun hu=>hit (show latticeFloorSite R u∈W by rw [(mem_latticeCoordinateCell_iff rp v u).mp hu];exact hv)) _

theorem integrable_areaStep {R:ℝ} (rp:0<R) (W:Finset Site) (g:Site→ℝ) :
    Integrable (areaStep R W g) volume := by
  apply integrable_finsetSum W
  intro z _
  apply (integrable_indicator_iff (measurableSet_latticeCoordinateCell _ _)).mpr
  refine integrableOn_const ?_ (by finiteness)
  intro h
  have H:=measureReal_latticeCoordinateCell rp z
  rw [measureReal_def,h,ENNReal.toReal_top] at H
  have pos : 0<(R⁻¹)^2:=by positivity
  linarith

theorem integral_areaStep {R:ℝ} (rp:0<R) (W:Finset Site) (g:Site→ℝ) :
    (∫ u,areaStep R W g u)=R⁻¹^2*∑z∈W,g z := by
  change (∫ u,∑z∈W,(latticeCoordinateCell R z).indicator (fun _=>g z) u)=_
  rw [integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_indicator (measurableSet_latticeCoordinateCell _ _),setIntegral_const,
      measureReal_latticeCoordinateCell rp z,smul_eq_mul]
  · intro z _
    have ht:=integrable_areaStep rp ({z}:Finset Site) g
    have eq:areaStep R {z} g=(latticeCoordinateCell R z).indicator (fun _=>g z):=by funext u; simp only [areaStep,Finset.sum_singleton]
    rw [eq] at ht;exact ht

theorem mesh_profile_riemann {R:ℕ→ℝ} (rp:∀j,0<R j) (W:ℕ→Finset Site) (g:ℕ→Site→ℝ)
    (ρ b:ℝ×ℝ→ℝ) (bi:Integrable b)
    (dom:∀ᶠ j in atTop,∀ᵐ u ∂(volume:Measure (ℝ×ℝ)),
      |if latticeFloorSite (R j) u∈W j then g j (latticeFloorSite (R j) u) else 0|≤b u)
    (lim:∀ᵐ u ∂(volume:Measure (ℝ×ℝ)),Tendsto
      (fun j=>if latticeFloorSite (R j) u∈W j then g j (latticeFloorSite (R j) u) else 0) atTop (𝓝 (ρ u))) :
    Tendsto (fun j=>(R j)⁻¹^2*∑z∈W j,g j z) atTop (𝓝 (∫u,ρ u)) := by
  let F:=fun j=>areaStep (R j) (W j) (g j)
  have out : Tendsto (fun j=>∫ u,F j u) atTop (𝓝 (∫u,ρ u)) := by
    apply tendsto_integral_filter_of_dominated_convergence b
    · exact .of_forall (fun j=>(integrable_areaStep (rp j) _ _).aestronglyMeasurable)
    · filter_upwards [dom] with j hj
      filter_upwards [hj] with u hu
      simpa only [F,areaStep_floor (rp j),Real.norm_eq_abs] using hu
    · exact bi
    · filter_upwards [lim] with u hu
      exact hu.congr (fun j=>(areaStep_floor (rp j) _ _ _).symm)
  exact out.congr (fun j=>integral_areaStep (rp j) _ _)

#print axioms mesh_profile_riemann
end KiwiLean.R404.Triangular.RecordCross
end
