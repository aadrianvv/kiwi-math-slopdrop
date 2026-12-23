import KiwiLean.R412.SearchClockPermutation
import KiwiLean.R412.SheetSize
import KiwiLean.R412.SearchBits

/-! Simultaneous renumbering of all LP blocks, keeping the SAME cash,
oscillation and coupling coordinates in the feasible rational point. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Adaptive.Sheet
open Threshold
variable {X I B L E : Type*} {N m n : ℕ} (S : Sheet X I B L E N)
  (J : S.Columns ≃ Fin m) (K : S.Columns ≃ Fin n) (y : Point m)

def movePoint : Point n := fun i=>y (J (K.symm i))

@[simp] theorem move_read (i : S.Columns) : S.movePoint J K y (K i)=y (J i) := by
  simp only [movePoint,K.symm_apply_apply]

abbrev movedReal : Fin n→ℝ := fun i=>(S.movePoint J K y i : ℝ)
abbrev originalReal : Fin m→ℝ := fun i=>(y i : ℝ)

theorem move_coorReads : (S.coor J.toEmbedding).SameReads y (S.coor K.toEmbedding) (S.movePoint J K y) :=
  ⟨fun _ _ _ => (S.move_read J K y _).symm,fun _ _ _ _ _ => (S.move_read J K y _).symm⟩

@[simp] theorem move_base (h : ℕ) : (S.coor K.toEmbedding).σ (S.movedReal J K y) h=
    (S.coor J.toEmbedding).σ (originalReal y) h :=
  funext fun a=>funext fun b=>congrArg Rat.cast ((S.move_coorReads J K y).base h a b).symm
@[simp] theorem move_extra (h i : ℕ) (c : X) : (S.coor K.toEmbedding).χ (S.movedReal J K y) h i c=
    (S.coor J.toEmbedding).χ (originalReal y) h i c :=
  funext fun a=>funext fun b=>congrArg Rat.cast ((S.move_coorReads J K y).extra h i c a b).symm

theorem move_gauge (j : Fin (N+1)) (p : Option (Fin (N+1)×X)) :
    (fun i => S.movedReal J K y (Pack.slots (S.base K.toEmbedding) j p i))=
      (fun i => originalReal y (Pack.slots (S.base J.toEmbedding) j p i)) :=
  funext fun _ => congrArg Rat.cast (S.move_read J K y _)

@[simp] theorem move_dist (j : Fin (N+1)) (e : E) :
    Ruler.distAt (S.axes K.toEmbedding j e) (S.movedReal J K y)=
      Ruler.distAt (S.axes J.toEmbedding j e) (originalReal y) :=
  funext fun _=>funext fun _=>congrArg Rat.cast (S.move_read J K y _)

@[simp] theorem move_scalar (j : Fin (N+1)) (e : E) :
    Ruler.scalarAt (S.axes K.toEmbedding j e) (S.movedReal J K y)=
      Ruler.scalarAt (S.axes J.toEmbedding j e) (originalReal y) :=
  funext fun _=>funext fun _=>congrArg Rat.cast (S.move_read J K y _)

theorem move_osc (j : Fin (N+1)) (e : E) (i : Fin (S.steps e+1)) :
    (fun a=> S.movedReal J K y (Ruler.osc (S.axes K.toEmbedding j e) i a))=
      (fun a=> originalReal y (Ruler.osc (S.axes J.toEmbedding j e) i a)) :=
  funext fun _=>congrArg Rat.cast (S.move_read J K y _)

theorem move_baseTests (H : (S.baseTests J.toEmbedding).Holds (originalReal y)) :
    (S.baseTests K.toEmbedding).Holds (S.movedReal J K y) := by
  unfold baseTests Tests.blocks at H ⊢
  simp only [Tests.holds_merge,Tests.holds_each,Tests.holds_box] at H ⊢
  refine ⟨fun i=>H.1 (J (K.symm i)),fun j => ?_,fun ⟨j,i,c⟩ => ?_⟩
  · have h := (Tests.holds_current S.graph S.z _ _ S.scale S.K S.uniform _ j).mp (H.2.1 j)
    apply (Tests.holds_current S.graph S.z _ _ S.scale S.K S.uniform _ j).mpr
    simpa only [move_base,move_gauge] using h
  · have h := (Tests.holds_earlier _ _ S.scale S.K S.uniform _ j i c).mp (H.2.2 (j,i,c))
    apply (Tests.holds_earlier _ _ S.scale S.K S.uniform _ j i c).mpr
    simpa only [move_base,move_extra,move_gauge] using h

theorem move_level (j : Fin (N+1)) (H : (S.atLevel J.toEmbedding j).Holds (originalReal y)) :
    (S.atLevel K.toEmbedding j).Holds (S.movedReal J K y) := by
  rintro ⟨e,i⟩
  have P := (S.ruler e).holds_equations (S.axes J.toEmbedding j e) (S.support_uniform e) (S.scale j) S.K (originalReal y)
  have Q := (S.ruler e).holds_equations (S.axes K.toEmbedding j e) (S.support_uniform e) (S.scale j) S.K (S.movedReal J K y)
  apply Q.mpr _ i
  simpa only [move_dist,move_scalar,move_osc] using P.mp (fun r => H ⟨e,r⟩)

theorem move_links (j : Fin (N+1)) (H : (S.linkTests J.toEmbedding j).Holds (originalReal y)) :
    (S.linkTests K.toEmbedding j).Holds (S.movedReal J K y) := by
  unfold linkTests at H ⊢
  rw [Tests.holds_links] at H ⊢
  change Coupled S.atlas S.parts ((S.coor K.toEmbedding).σ (S.movedReal J K y) j)
    (fun e => Ruler.distAt (S.axes K.toEmbedding j e) (S.movedReal J K y))
  change Coupled S.atlas S.parts ((S.coor J.toEmbedding).σ (originalReal y) j)
    (fun e => Ruler.distAt (S.axes J.toEmbedding j e) (originalReal y)) at H
  simpa only [move_base,move_dist] using H

theorem move_feasible (H : (S.matrix J.toEmbedding).feasible y) :
    (S.matrix K.toEmbedding).feasible (S.movePoint J K y) := by
  have h := ((S.tests J.toEmbedding).rat_matrix y).mpr H
  apply ((S.tests K.toEmbedding).rat_matrix _).mp
  rw [tests,Tests.holds_merge,Tests.holds_each] at h ⊢
  refine ⟨S.move_baseTests J K y h.1,fun j => ?_⟩
  rw [Tests.holds_merge]
  obtain ⟨a,b⟩ := (Tests.holds_merge _ _ _).mp (h.2 j)
  exact ⟨S.move_level J K y j a,S.move_links J K y j b⟩

theorem move_precision {b : ℕ} (P : Precision y b) : Precision (S.movePoint J K y) b := by
  obtain ⟨d,h,hb,H⟩:=P
  exact ⟨d,h,hb,fun i=>H (J (K.symm i))⟩

#print axioms move_feasible
#print axioms move_precision
end KiwiLean.R412.Adaptive.Sheet
