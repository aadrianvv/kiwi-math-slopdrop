import KiwiLean.R404.TriangularCutFaces
import KiwiLean.R398.OuterFaceDarts
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! R404: integer chain of the elementary triangles meeting a finite
set of actual triangular sites. Interior sides cancel exactly. The
boundary is supported on open-neighbor candidate edges and its
left-ray scan at any site of the finite set is -1. This avoids
assuming that the projected polygonal exterior is simple. -/

noncomputable section

open Set Finset Finsupp
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular

def exteriorNeighbors (A : Set Site) : Set Site := {y | y ∉ A ∧ ∃ x ∈ A, adjacent x y}

private def minusSites (A : Finset Site) (u : Site) : Finset Site := A.image fun a => a-u

@[simp] private theorem mem_minusSites (A : Finset Site) (s u : Site) :
    s ∈ minusSites A u ↔ s+u ∈ A := by
  simp [minusSites,Finset.mem_image,sub_eq_iff_eq_add]

def starLowerOrigins (A : Finset Site) : Finset Site :=
  A ∪ minusSites A (0,1) ∪ minusSites A (1,0)

def starUpperOrigins (A : Finset Site) : Finset Site :=
  minusSites A (0,1) ∪ minusSites A (1,0) ∪ minusSites A (1,1)

theorem mem_starLowerOrigins (A : Finset Site) (i j : ℤ) :
    (i,j) ∈ starLowerOrigins A ↔ (i,j) ∈ A ∨ (i,j+1) ∈ A ∨ (i+1,j) ∈ A := by
  simp [starLowerOrigins, Finset.mem_union]

theorem mem_starUpperOrigins (A : Finset Site) (i j : ℤ) :
    (i,j) ∈ starUpperOrigins A ↔ (i,j+1) ∈ A ∨ (i+1,j) ∈ A ∨ (i+1,j+1) ∈ A := by
  simp [starUpperOrigins, Finset.mem_union]

def starLowerChain (z : Site) : CutEdge →₀ ℤ :=
  single (hEdge z.1 z.2) 1 - single (dEdge z.1 z.2) 1 - single (vEdge z.1 z.2) 1

def starUpperChain (z : Site) : CutEdge →₀ ℤ :=
  single (vEdge (z.1+1) z.2) 1 - single (hEdge z.1 (z.2+1)) 1 + single (dEdge z.1 z.2) 1

def starBoundaryChain (A : Finset Site) : CutEdge →₀ ℤ :=
  (∑ z ∈ starLowerOrigins A, starLowerChain z) + (∑ z ∈ starUpperOrigins A, starUpperChain z)

def evalCutChain (g : CutEdge → ℤ) : (CutEdge →₀ ℤ) →ₗ[ℤ] ℤ := linearCombination ℤ g

def cutEdgeScan (x y : ℤ) (e : CutEdge) : ℤ :=
  DartLoop.lowerRay x y (cutEdgeStart e) (cutEdgeEnd e)

private theorem cutEdgeScan_hEdge (x y i j : ℤ) : cutEdgeScan x y (hEdge i j) = 0 := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,hEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem cutEdgeScan_vEdge (x y i j : ℤ) :
    cutEdgeScan x y (vEdge i j) = DartLoop.mark (j = y ∧ i ≤ x) := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,vEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem cutEdgeScan_dEdge (x y i j : ℤ) :
    cutEdgeScan x y (dEdge i j) = -DartLoop.mark (j = y ∧ i+1 ≤ x) := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,dEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem eval_starLowerChain_scan (x y : ℤ) (z : Site) :
    evalCutChain (cutEdgeScan x y) (starLowerChain z) = -DartLoop.mark (z = (x,y)) := by
  rcases z with ⟨i,j⟩
  simp only [evalCutChain,starLowerChain,map_sub,Finsupp.linearCombination_single,one_smul,
    cutEdgeScan_hEdge,cutEdgeScan_vEdge,cutEdgeScan_dEdge,DartLoop.mark,Prod.mk.injEq]
  split_ifs <;> omega

private theorem eval_starUpperChain_scan (x y : ℤ) (z : Site) :
    evalCutChain (cutEdgeScan x y) (starUpperChain z) = 0 := by
  rcases z with ⟨i,j⟩
  simp [evalCutChain,starUpperChain,cutEdgeScan_hEdge,cutEdgeScan_vEdge,cutEdgeScan_dEdge]

theorem eval_starBoundaryChain_scan_of_mem (A : Finset Site) {z : Site} (hz : z ∈ A) :
    evalCutChain (cutEdgeScan z.1 z.2) (starBoundaryChain A) = -1 := by
  rcases z with ⟨x,y⟩
  have hz' : (x,y) ∈ starLowerOrigins A := (mem_starLowerOrigins A x y).mpr (Or.inl hz)
  simp only [starBoundaryChain,map_add,map_sum,eval_starLowerChain_scan,eval_starUpperChain_scan,
    Finset.sum_const_zero,add_zero,DartLoop.mark,neg_ite,neg_zero,Finset.sum_ite_eq',hz',ite_true]

def cutEdgeGradient (g : Site → ℤ) (e : CutEdge) : ℤ := g (cutEdgeEnd e) - g (cutEdgeStart e)

theorem eval_starBoundaryChain_gradient (A : Finset Site) (g : Site → ℤ) :
    evalCutChain (cutEdgeGradient g) (starBoundaryChain A) = 0 := by
  have hL (z : Site) : evalCutChain (cutEdgeGradient g) (starLowerChain z) = 0 := by
    simp only [evalCutChain,starLowerChain,map_sub,Finsupp.linearCombination_single,one_smul,
      cutEdgeGradient,hEdge,vEdge,dEdge,cutEdgeStart,cutEdgeEnd]
    abel
  have hU (z : Site) : evalCutChain (cutEdgeGradient g) (starUpperChain z) = 0 := by
    simp only [evalCutChain,starUpperChain,map_sub,map_add,Finsupp.linearCombination_single,one_smul,
      cutEdgeGradient,hEdge,vEdge,dEdge,cutEdgeStart,cutEdgeEnd]
    abel
  simp only [starBoundaryChain,map_add,map_sum,hL,hU,Finset.sum_const_zero,add_zero]

private theorem lower_at_h (z : Site) (i j : ℤ) :
    starLowerChain z (hEdge i j) = if z = (i,j) then 1 else 0 := by
  rcases z with ⟨a,b⟩
  simp [starLowerChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq]

private theorem lower_at_v (z : Site) (i j : ℤ) :
    starLowerChain z (vEdge i j) = if z = (i,j) then -1 else 0 := by
  rcases z with ⟨a,b⟩
  simp [starLowerChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq,neg_ite]

private theorem lower_at_d (z : Site) (i j : ℤ) :
    starLowerChain z (dEdge i j) = if z = (i,j) then -1 else 0 := by
  rcases z with ⟨a,b⟩
  simp [starLowerChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq,neg_ite]

private theorem upper_at_h (z : Site) (i j : ℤ) :
    starUpperChain z (hEdge i j) = if z = (i,j-1) then -1 else 0 := by
  rcases z with ⟨a,b⟩
  have he : a = i ∧ b+1 = j ↔ a = i ∧ b = j-1 := by omega
  simp [starUpperChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq,he,neg_ite]

private theorem upper_at_v (z : Site) (i j : ℤ) :
    starUpperChain z (vEdge i j) = if z = (i-1,j) then 1 else 0 := by
  rcases z with ⟨a,b⟩
  have he : a+1 = i ∧ b = j ↔ a = i-1 ∧ b = j := by omega
  simp [starUpperChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq,he]

private theorem upper_at_d (z : Site) (i j : ℤ) :
    starUpperChain z (dEdge i j) = if z = (i,j) then 1 else 0 := by
  rcases z with ⟨a,b⟩
  simp [starUpperChain,Finsupp.single_apply,hEdge,vEdge,dEdge,Prod.mk.injEq]

theorem starBoundaryChain_hEdge (A : Finset Site) (i j : ℤ) :
    starBoundaryChain A (hEdge i j) =
      DartLoop.mark ((i,j) ∈ starLowerOrigins A) - DartLoop.mark ((i,j-1) ∈ starUpperOrigins A) := by
  simp only [starBoundaryChain,Finsupp.add_apply,Finsupp.finsetSum_apply,lower_at_h,upper_at_h,
    Finset.sum_ite_eq',DartLoop.mark,neg_ite,neg_zero,sub_eq_add_neg]
  split_ifs <;> rfl

theorem starBoundaryChain_vEdge (A : Finset Site) (i j : ℤ) :
    starBoundaryChain A (vEdge i j) =
      DartLoop.mark ((i-1,j) ∈ starUpperOrigins A) - DartLoop.mark ((i,j) ∈ starLowerOrigins A) := by
  simp only [starBoundaryChain,Finsupp.add_apply,Finsupp.finsetSum_apply,lower_at_v,upper_at_v,
    Finset.sum_ite_eq',DartLoop.mark,neg_ite,neg_zero,sub_eq_add_neg,add_comm]

theorem starBoundaryChain_dEdge (A : Finset Site) (i j : ℤ) :
    starBoundaryChain A (dEdge i j) =
      DartLoop.mark ((i,j) ∈ starUpperOrigins A) - DartLoop.mark ((i,j) ∈ starLowerOrigins A) := by
  simp only [starBoundaryChain,Finsupp.add_apply,Finsupp.finsetSum_apply,lower_at_d,upper_at_d,
    Finset.sum_ite_eq',DartLoop.mark,neg_ite,neg_zero,sub_eq_add_neg,add_comm]
  split_ifs <;> rfl

#print axioms eval_starBoundaryChain_scan_of_mem
#print axioms eval_starBoundaryChain_gradient

end KiwiLean.R404.Triangular
