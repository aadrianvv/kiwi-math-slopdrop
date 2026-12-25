import KiwiLean.R404.RingPhysicalBlowupEscape
import Mathlib.Order.Filter.AtTopBot.Field
/-! # A whole ordinary open neighborhood of every buffered escape is absent at all large remote meshes
No Hausdorff regularity of digital boundaries is presupposed. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex KiwiLean.R404.Triangular
def normalizedPhysicalBlowup (c:ℝ) (E:Set ℂ) : Set ℂ :=
  {z|(c:ℂ)*z∈unionTiles (physicalBlowup c E)}
def PositiveExteriorEscape (E:Set ℂ) : Prop :=
  ∀ z∉E,∀ R:ℝ,∃ K:Set ℂ,IsPreconnected K ∧ z∈K ∧ (∃ w∈K,R<‖w‖) ∧
    ∃ e:ℝ,0<e ∧ Disjoint (cthickening e K) E

theorem blowup_exterior_neighborhood {E:Set ℂ} {B:ℝ} (bp:0≤B)
    (bound:∀z∈E,‖z‖≤B) (out:PositiveExteriorEscape E) {z:ℂ} (outside:z∉E) :
    ∃ t:ℝ,0<t ∧ ∀ᶠ c:ℝ in atTop,Disjoint (ball z t) (normalizedPhysicalBlowup c E) := by
  obtain ⟨K,conn,kz,⟨w,kw,far⟩,e,ep,separated⟩:=out z outside (B+3)
  let t:=e/3
  have pos:0<t:=by dsimp [t];positivity
  let L:=K∪closedBall z t
  have join:IsPreconnected L:=IsPreconnected.union z kz (mem_closedBall_self pos.le) conn
    (convex_closedBall z t).isPreconnected
  have thick:L⊆cthickening t K:=union_subset (self_subset_cthickening K) (closedBall_subset_cthickening kz t)
  have cut:Disjoint (cthickening t L) E:=separated.mono_left
    ((cthickening_subset_of_subset _ thick).trans ((cthickening_cthickening_subset pos.le pos.le K).trans
      (cthickening_mono (by dsimp [t];linarith : t+t≤e) K)))
  refine ⟨t,pos,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/t)] with c large scale
  have cp:0<c:=by linarith only [large]
  have roomy:2≤c*t:=(div_le_iff₀ pos).mp scale
  have dom:=disk_domain (show 0≤c*B+1 by positivity)
  have endp:c*(B+3)<c*‖w‖:=mul_lt_mul_of_pos_left far cp
  have dis:=buffered_escape_excludes cp roomy dom (blowup_shadow_bounded cp bound)
    (B:=c*B+1) (fun _ hx=>hx) join cut (show w∈L from .inl kw)
    (by linarith only [endp,large] : c*B+1+1<c*‖w‖)
  apply disjoint_left.mpr
  rintro v hv hit
  obtain ⟨x,own,cell⟩:=mem_union.mp hit
  exact disjoint_left.mp dis ⟨_,⟨v,.inr (ball_subset_closedBall hv),rfl⟩,cell⟩ own
#print axioms blowup_exterior_neighborhood
end KiwiLean.R398.Arm.Transform.Stop.Peel
