import KiwiLean.R404.RingRoughChildPrice
import KiwiLean.R404.RingTrueRowAbsorb

/-! The number of packet colours only depends on the one-arm enlargement
factor. Every interval at a given level shares a single observation cap. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer

theorem rough_row_step {V : Set Site} (D : Pointed V) (dom : Domain V)
    {a b w h c u : ℝ} (cp : 1 ≤ c) (wp : 0 < w) (hp : 0 < h) (hw : h ≤ w)
    (thin : 20*((c+1)*w) ≤ min (min (1/100) u) (min b (min a (2*π-a))))
    (fine : 3*(tileConstant*(radius V)^(-holder)) ≤ h/2)
    (F : Set Site) (away : ∀ x ∈ F, b ≤ D.tipDist a x)
    {m K : ℕ} (kp : 0 < K) (width : 20*c ≤ (K:ℝ))
    (marks : ∀ j < 2*m, gridMark a h j ∈ Icc a (a+w))
    (quarter : (siteLaw critical).real (arm V (D.tipDist a) u b) ≤ 1/4)
    (short : ∀ t, (siteLaw critical).real (arm V (D.tipDist t) (2*h) (c*(2*h))) ≤ 1/8)
    (old : (∑ j ∈ range m, D.capPrice a (2*h) F j) ≤ 8*(K:ℝ)) :
    (∑ j ∈ range (2*m), D.capPrice a h F j) ≤ 8*(K:ℝ) := by
  let e := tileConstant*(radius V)^(-holder)
  let H := 10*(c*h)
  let E := {x | D.tipDist a x ≤ u}
  have allowed : (siteLaw critical).real (roomPortCross V E F) ≤ 1/4 := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) quarter
    rintro ω ⟨x,hx,y,hy,path⟩
    exact ⟨x,y,hx,away y hy,path⟩
  have fit (j : ℕ) (hj : j < 2*m) : gridInterval a h H j ⊆ Icc 0 (2*π) := by
    obtain ⟨_,left,right,_⟩ := patch_numerics cp wp hp hw (marks j hj) thin
    exact Icc_subset_Icc (sub_nonneg.mpr left) (le_sub_iff_add_le.mp right)
  have inside (j : ℕ) (hj : j < 2*m) : rimPort D (gridInterval a h H j) ⊆ E := by
    obtain ⟨_,_,_,_,space⟩ := patch_numerics cp wp hp hw (marks j hj) thin
    have common : ∀ t ∈ gridInterval a h H j, |t-a| ≤ w+H := by
      intro t ht
      have m0 := marks j hj
      have hl := ht.1
      have hr := ht.2
      rw [abs_le]
      constructor <;> linarith only [wp,m0.1,m0.2,hl,hr]
    have ew : e ≤ w := by change 3*e ≤ h/2 at fine; linarith only [hp,hw,fine]
    intro x hx
    have small : w+H+e ≤ u := (add_le_add le_rfl ew).trans space
    exact (D.actual_packet_common_cap D.toDiskMap.power_mesh common hx).trans small
  have size : 2*H ≤ (K:ℝ)*h := by
    dsimp only [H]
    linarith only [mul_le_mul_of_nonneg_right width hp.le]
  have packets := D.true_grid_budget dom.1 E F (2*m) K kp size hp.le fit inside allowed
  have twice : 8*(K:ℝ) = 2*(4*(K:ℝ)) := by ring
  rw [twice] at old ⊢
  exact true_two_child_absorb m _ _ _ old packets
    (fun j hj => D.rough_child_price dom cp wp hp hw thin fine F away j (marks j hj) (short _))

#print axioms rough_row_step
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
