import KiwiLean.R404.DriveClearance
import KiwiLean.R404.DriveCoreUniversal

/-! A compact probe is allowed to move with the normalization.
The clearance changes by at most the uniform displacement. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem clearance_shift {K J D : Set ℂ} {e : ℝ} (p : 0 < e) (near : J ⊆ thickening e K) :
    clearance K D - clearance J D ≤ e := by
  by_contra! h
  obtain ⟨r,lt,gt⟩ := exists_between (show clearance J D < clearance K D - e by linarith)
  have rp := (clearance_unit J D).1.trans_lt lt
  have sm : r < 1 := by linarith only [gt,p,(clearance_unit K D).2]
  apply lt.not_ge (clearance_ge rp.le sm.le ?_)
  intro x hx
  obtain ⟨y,hy,xy⟩ := mem_thickening_iff.mp hx
  obtain ⟨z,hz,yz⟩ := mem_thickening_iff.mp (near hy)
  exact fits_of_lt_clearance (show r+e < clearance K D by linarith)
    (mem_thickening_iff.mpr ⟨z,hz,(dist_triangle x y z).trans_lt (add_lt_add xy yz)⟩)

theorem clearance_moving {K : Set ℂ} (comp : IsCompact K) (conn : IsPreconnected K)
    (z : 0 ∈ K) {J : ℕ → Set ℂ}
    (near : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, J n ⊆ thickening e K ∧ K ⊆ thickening e (J n)) :
    VariableTest (fun n => clearance (J n)) (clearance K) := by
  refine ⟨fun _ => clearance_unit _,?_⟩
  intro i hi A D kernel
  apply ((clearance_test comp conn z).kernel A D kernel).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro e ep
  filter_upwards [hi.eventually (near _ (half_pos ep))] with n good
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply abs_le.mpr
  exact ⟨by linarith only [clearance_shift (D:=A n) (half_pos ep) good.2],
    clearance_shift (half_pos ep) good.1⟩

theorem clearance_images {K : Set ℂ} (comp : IsCompact K) (conn : IsPreconnected K)
    (z : 0 ∈ K) {f : ℂ → ℂ} (c : ContinuousOn f K) (zero : f 0 = 0)
    {F : ℕ → ℂ → ℂ} (lim : TendstoUniformlyOn F f atTop K) :
    DomainTest (clearance (f '' K)) ∧
    VariableTest (fun n => clearance (F n '' K)) (clearance (f '' K)) := by
  have h := comp.image_of_continuousOn c
  have i := conn.image f c
  have j : 0 ∈ f '' K := ⟨0,z,zero⟩
  refine ⟨clearance_test h i j,clearance_moving h i j ?_⟩
  intro e ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim e ep] with n near
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hx,by rw [dist_comm];exact near x hx⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hx,near x hx⟩

#print axioms clearance_images

end
end KiwiLean.R404.Triangular.Drive
