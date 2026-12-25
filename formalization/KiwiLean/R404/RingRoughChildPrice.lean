import KiwiLean.R404.RingLinearMissPrice
import KiwiLean.R404.RingActualLinearWall
import KiwiLean.R404.RingAngularMeshBudget
import KiwiLean.R404.RingLocalPitchNumbers

/-! On a patch of the actual boundary, a child's mixed crossing to the fixed
far set is charged to its true packet and a quarter of its parent's price. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer

def capPrice {V : Set Site} (D : Pointed V) (a h : ℝ) (F : Set Site) (j : ℕ) : ℝ :=
  (siteLaw critical).real (mixedReach V {x | D.tipDist (gridMark a h j) x ≤ h} F)

theorem shift_tip_bound {V : Set Site} (D : Pointed V) (x : Site) (a t : ℝ) :
    D.tipDist a x ≤ D.tipDist t x + |t-a| :=
  (dist_triangle _ (direction t) _).trans (add_le_add le_rfl (Boundary.upper _ _))

theorem mixed_source_mono {V A E F : Set Site} (sub : A ⊆ E) :
    (siteLaw critical).real (mixedReach V A F) ≤ (siteLaw critical).real (mixedReach V E F) := by
  have one : roomPortCross V A F ⊆ roomPortCross V E F := by
    rintro ω ⟨x,xa,y,yf,p⟩
    exact ⟨x,sub xa,y,yf,p⟩
  exact measureReal_mono (fun _ h => ⟨one h.1,one h.2⟩) (measure_ne_top _ _)

theorem rough_child_price {V : Set Site} (D : Pointed V) (dom : Domain V)
    {a b w h c u : ℝ} (cp : 1 ≤ c) (wp : 0 < w) (hp : 0 < h) (hw : h ≤ w)
    (thin : 20*((c+1)*w) ≤ min (min (1/100) u) (min b (min a (2*π-a))))
    (fine : 3*(tileConstant*(radius V)^(-holder)) ≤ h/2)
    (F : Set Site) (away : ∀ x ∈ F, b ≤ D.tipDist a x)
    (j : ℕ) (mark : gridMark a h j ∈ Icc a (a+w))
    (short : (siteLaw critical).real (arm V (D.tipDist (gridMark a h j)) (2*h) (c*(2*h))) ≤ 1/8) :
    D.capPrice a h F j ≤
      (siteLaw critical).real (twoColorPacket D (gridInterval a h (10*(c*h)) j) F) +
        D.capPrice a (2*h) F (j/2) / 4 := by
  let θ := gridMark a h j
  let e := tileConstant*(radius V)^(-holder)
  have ep : 0 ≤ e := (mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)).le
  change 3*e ≤ h/2 at fine
  obtain ⟨_,left,right,gap,_⟩ := patch_numerics cp wp hp hw mark thin
  have ch : h ≤ c*h := le_mul_of_one_le_left hp.le cp
  have buffer : 2*(4*(c*h)+e) < 10*(c*h) := by linarith only [ch,hp,fine]
  have far : ∀ x ∈ F, 4*(c*h) < D.tipDist θ x := by
    intro x xf
    have move : |θ-a| ≤ w := abs_le.mpr ⟨by linarith [show a ≤ θ from mark.1],
      by linarith only [show θ ≤ a+w from mark.2]⟩
    linarith only [away x xf, D.shift_tip_bound x a θ, move, gap]
  have wall := D.literal_linear_wall_data hp.le left right buffer
  have spare : h+3*e ≤ 3*(c*h) := by linarith only [ch,hp,fine]
  have room : 3*(c*h) < 4*(c*h)-3*e := by linarith only [ch,hp,fine]
  refine (linear_wall_mixed_price dom wall ep spare room far).trans (add_le_add
    (mixed_source_mono (openBank_in_packet D _ _)) ?_)
  have parent := mixed_source_mono (F:=F) (V:=V) (D.cap_in_dyadic_parent a j hp.le fine)
  have sub : roomPortCross V {x | D.tipDist θ x ≤ h+3*e} {x | 3*(c*h)-2*e ≤ D.tipDist θ x}
      ⊆ arm V (D.tipDist θ) (2*h) (c*(2*h)) := by
    rintro ω ⟨x,hx,y,hy,path⟩
    change D.tipDist θ x ≤ h+3*e at hx
    change 3*(c*h)-2*e ≤ D.tipDist θ y at hy
    exact ⟨x,y,by linarith only [hx,fine,hp],by linarith only [hy,ch,hp,fine,ep],path⟩
  have cheap := (measureReal_mono sub (measure_ne_top (siteLaw critical) _)).trans short
  refine (mul_le_mul_of_nonneg_left (mul_le_mul parent cheap measureReal_nonneg measureReal_nonneg)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  change 2*(D.capPrice a (2*h) F (j/2)*(1/8)) = _
  ring

#print axioms rough_child_price
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
