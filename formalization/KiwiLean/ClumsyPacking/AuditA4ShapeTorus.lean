import KiwiLean.ClumsyPacking.AuditA4Shape
import KiwiLean.ClumsyPacking.AuditA4Incidence

namespace KiwiLean.AuditA4
open SimpleGraph

variable {k N : ℕ}

def treeRank (C : Shape k) (v : ↥C.cells) : ℤ := height v.val
def treeLabel (N : ℕ) (C : Shape k) (v : ↥C.cells) : Torus N := reducePoint N v.val
def reducedCells (N : ℕ) (C : Shape k) : Finset (Torus N) := C.cells.image (reducePoint N)

theorem tree_edge_rank_ne (C : Shape k) {a b : ↥C.cells} (h : (shapeTree C).Adj a b) :
    treeRank C a≠treeRank C b := by
  have H := unitStep_height_ne_zero ((shapeTree_le C) h)
  rw [map_sub] at H
  intro hab
  change height a.val=height b.val at hab
  exact H (sub_eq_zero.mpr hab.symm)

theorem tree_edge_step (C : Shape k) (a : OrientedEdge (shapeTree C) (treeRank C)) :
    edgeStep (fun v : ↥C.cells => v.val) a = east ∨
      edgeStep (fun v : ↥C.cells => v.val) a = north :=
  positive_unitStep ((shapeTree_le C) a.prop.1) a.prop.2

theorem treeLabel_injective [NeZero N] (C : Shape k) (hN : 2*((k:ℤ)-1)<(N:ℤ)) :
    Function.Injective (treeLabel N C) := by
  intro u v h
  exact Subtype.ext (eq_of_reduce_eq_inBox hN (shape_inBox C u) (shape_inBox C v) h)

theorem treeLabel_edge_step (C : Shape k) (a : OrientedEdge (shapeTree C) (treeRank C)) :
    edgeStep (treeLabel N C) a = reducePoint N east ∨
      edgeStep (treeLabel N C) a = reducePoint N north := by
  change reducePoint N a.val.2.val-reducePoint N a.val.1.val = _ ∨ _
  have E : edgeStep (treeLabel N C) a =
      reducePoint N (a.val.2.val-a.val.1.val) := (map_sub _ _ _).symm
  have H := tree_edge_step C a
  change a.val.2.val-a.val.1.val=east ∨ a.val.2.val-a.val.1.val=north at H
  change edgeStep (treeLabel N C) a=_ ∨ edgeStep (treeLabel N C) a=_
  rw [E]
  exact H.imp (congrArg (reducePoint N)) (congrArg (reducePoint N))

theorem shape_sync_rank [NeZero N] (A C : Shape k) (hN : 2<(N:ℤ))
    {a a' : ↥A.cells} {b b' : ↥C.cells}
    (ha : (shapeTree A).Adj a a') (hb : (shapeTree C).Adj b b')
    (he : treeLabel N A a'-treeLabel N A a=treeLabel N C b'-treeLabel N C b)
    (hr : treeRank A a<treeRank A a') :
    treeRank C b<treeRank C b' :=
  synchronized_height hN ((shapeTree_le A) ha) ((shapeTree_le C) hb) he hr

theorem tree_supportDiffs_eq (N : ℕ) (A C : Shape k) :
    supportDiffs (treeLabel N A) (treeLabel N C)=diff (reducedCells N A) (reducedCells N C) := by
  ext x
  rw [mem_supportDiffs]
  constructor
  · rintro ⟨⟨⟨a,c⟩,h⟩⟩
    exact Finset.mem_image.mpr
      ⟨(reducePoint N a.val,reducePoint N c.val),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ a.prop,Finset.mem_image_of_mem _ c.prop⟩,h⟩
  · intro hx
    obtain ⟨⟨a,c⟩,hm,h⟩ := Finset.mem_image.mp hx
    obtain ⟨hA,hC⟩ := Finset.mem_product.mp hm
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨⟨(⟨a,ha⟩,⟨c,hc⟩),h⟩⟩

noncomputable def hCount (C : Shape k) :=
  directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) east

noncomputable def vCount (C : Shape k) :=
  directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) north

theorem directionCount_reduce [NeZero N] (C : Shape k) (hN : 2<(N:ℤ)) {e : Point}
    (he : unitStep e) :
    directionCount (shapeTree C) (treeLabel N C) (treeRank C) (reducePoint N e) =
      directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) e := by
  unfold directionCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  have E : edgeStep (treeLabel N C) a =
      reducePoint N (a.val.2.val-a.val.1.val) := (map_sub _ _ _).symm
  rw [E]
  constructor
  · exact eq_of_reduce_eq_inBox hN (unitStep_inBox ((shapeTree_le C) a.prop.1)) (unitStep_inBox he)
  · exact congrArg (reducePoint N)

theorem east_ne_north_reduced [NeZero N] (hN : 2<(N:ℤ)) :
    reducePoint N east≠reducePoint N north := by
  intro h
  have H := eq_of_reduce_eq_inBox (R:=1) (by linarith) (by norm_num [InBox,east]) (by norm_num [InBox,north]) h
  have HE := congrArg Prod.fst H
  norm_num [east,north] at HE

theorem shape_forest_difference [NeZero N] (A C : Shape k)
    (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ)) :
    hCount A*hCount C+vCount A*vCount C+(diff (reducedCells N A) (reducedCells N C)).card≤
      A.cells.card*C.cells.card := by
  have H := finite_forest_difference_le (shapeTree A) (shapeTree C) (treeLabel N A) (treeLabel N C)
    (treeRank A) (treeRank C) (reducePoint N east) (reducePoint N north) (by intro a a' b b'; exact shape_sync_rank A C hN)
    (east_ne_north_reduced hN) (treeLabel_injective C hBox) (shapeTree_isTree A).isAcyclic
    (tree_edge_rank_ne A) (treeLabel_edge_step A)
  simpa only [directionCount_reduce _ hN (show unitStep east from Or.inl rfl),
    directionCount_reduce _ hN (show unitStep north from Or.inr (Or.inl rfl)),
    tree_supportDiffs_eq,Fintype.card_coe,hCount,vCount] using H

#print axioms shape_forest_difference
end KiwiLean.AuditA4
