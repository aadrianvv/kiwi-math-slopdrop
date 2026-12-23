import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.Dec23PhysicalVolumeFourier
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! The critical lattice-local Fisher upper bound at every forward-difference
order. We derive it from just the published-and-formalized R398 disk
prefactor, not the GPS near-critical limit, percolation-arm stability,
convergence of mass functions, positive-record tests, or any critical
cluster-volume tail law. See optional native adapter for zero assumptions. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open RectangleCrossing
open KiwiLean.R398.Arm RectPivotal

theorem critical_fisher_geometry {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) :
    FisherGeometry (fun _ => critical) := by
  obtain ⟨K,k,hK,hk,arm⟩ := critical_box_arms_from_disk_limit hc lim
  obtain ⟨q,pq,strip⟩ := record_critical_strip_windows
  have q1 : q≤1 := ((strip 1).lower 1 (by decide) le_rfl).trans measureReal_le_one
  have flip : unitInterval.symm critical = critical := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    norm_num [critical]
  let a := q^((2*100+1):ℕ)
  have ap : 0<a := pow_pos pq _
  have a1 : a≤1 := pow_le_one₀ pq.le q1
  refine ⟨K,k,a^4,a,a^4,a^4,a,1/4,hK.le,hk,by positivity,ap,a1,by positivity,by positivity,ap,by norm_num,?_⟩
  apply Filter.Eventually.of_forall
  intro _R
  refine ⟨by norm_num [critical],by norm_num [critical],?_⟩
  intro s hs _
  exact fisher_from_true_strips (fun L hL _ => (arm _ hL).2) (fun L hL _ => (arm _ hL).1)
    (strip (6*s)) (flip.symm ▸ strip (6*s)) hs (by omega) (by decide : 100≤100) (by decide) (by omega)

theorem critical_local_difference_upper_from_disk {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) (j : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass critical) n| ≤ B := by
  have sides : ∀ s : ℕ, 0<s → CrosscutTwoSides s := fun _ hs r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  exact physical_fisher_cardinal_difference simpleOuterFaceBoundary sides (fun _=>critical)
    (critical_fisher_geometry hc lim) j

#print axioms critical_fisher_geometry
#print axioms critical_local_difference_upper_from_disk
end KiwiLean.R404.Triangular
