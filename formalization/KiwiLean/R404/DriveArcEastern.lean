import KiwiLean.R404.DriveArcRun

/-! Place the angular origin at an east corner. Every west label
then lies in a fixed bounded interval of the same angular lift,
even when only a tiny part of the west side is selected. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

def westSite (n : ℕ) := column true n (floorStart true n) (floorStop true 2 n)

theorem east_cut :
    ∃ (E : ∀ n, Pointed (sites n)) (v : ℂ), (∀ n, (E n).toDiskMap = charts n) ∧
      Tendsto (fun n => (E n).d) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, (E n).edge 0 ∉ unionTiles (westSite n) ∧
        dist ((charts n).project ((E n).edge 0)) (Square.image n false true) ≤ 1/100 := by
  let x := fun n => vertex n false true
  choose y exp using fun n => edge_witness n false true
  let m := fun n => middle (x n) (y n)
  have unit (n) : ‖(charts n).project (m n)‖ = 1 := by
    let D : Pointed (sites n) := ⟨charts n,1,norm_one⟩
    simpa only [Pointed.relative,D,inv_one,one_mul] using D.relative_norm (exp n).mem
  let E := fun n => (⟨charts n,(charts n).project (m n),unit n⟩ : Pointed (sites n))
  have base (n) : (E n).edge 0 = m n := by
    rw [Pointed.edge_zero]
    exact (charts n).right (frontier_subset_closure (exp n).mem)
  have seq : Tendsto (fun n => center (x n)/(lengthScale n:ℂ)) atTop (𝓝 ⟨3,sqrt 3⟩) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    apply Complex.ext
    · rw [Complex.div_ofReal_re]
      change (3:ℝ) = (((n:ℤ):ℝ)+((n:ℤ):ℝ)/2)/lengthScale n
      push_cast
      unfold lengthScale
      field_simp
      ring
    rw [Complex.div_ofReal_im]
    change sqrt 3 = (sqrt 3*((n:ℤ):ℝ)/2)/lengthScale n
    push_cast
    unfold lengthScale
    field_simp
  have shift : Tendsto (fun n => m n/(lengthScale n:ℂ)) atTop (𝓝 ⟨3,sqrt 3⟩) := by
    apply seq.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg)
      _ (tendsto_const_nhds.div_atTop scale_big (a:=(1:ℝ)))
    intro n
    rw [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,dist_comm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold lengthScale;positivity)]
    exact div_le_div_of_nonneg_right (tile_bound (middle_tile (exp n).adj))
      (by unfold lengthScale;positivity)
  obtain ⟨v,hv⟩ := chart_limit (z:=m)
    (Eventually.of_forall fun n => frontier_subset_closure (exp n).mem) shift
  refine ⟨E,v,fun _ => rfl,hv,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),mesh_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)] with n np small
  rw [base]
  refine ⟨?_,((charts n).power_mesh _ (exp n).inside _ (middle_tile (exp n).adj) _
    (center_tile _)).trans small.le⟩
  intro mem
  have e := (exp n).adj
  have z : (y n).1 = -(n:ℤ)-1 :=
    ((Arc.midpoint (outside _ _ _ _) (exp n)).mp mem).1
  simp only [vertex,innerX,Bool.false_eq_true,ite_false,adjacent,
    abs_eq (by norm_num : (0:ℤ) ≤ 1)] at e
  omega

#print axioms east_cut

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
