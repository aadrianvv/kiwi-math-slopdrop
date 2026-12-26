import KiwiLean.R404.QuadWall
import KiwiLean.R404.QuadSquareInset

/-! Labels on the two outer columns of the rhombus.
A change of label on the boundary can only occur at one of
the two lattice triangles at the ends of the chosen run. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def outerX (w : Bool) (n : ℕ) : ℤ := if w then -(n:ℤ)-1 else (n:ℤ)+1
def innerX (w : Bool) (n : ℕ) : ℤ := if w then -(n:ℤ) else n
def rise (w : Bool) : ℤ := if w then 0 else 1

def column (w : Bool) (n : ℕ) (l h : ℤ) :=
  {y : Site | y.1 = outerX w n ∧ l ≤ y.2 ∧ y.2 ≤ h}

structure Run (w : Bool) (n : ℕ) (l h : ℤ) : Prop where
  low : -(n:ℤ)+1 ≤ l+rise w
  high : h+rise w ≤ n
  whole : l ≤ h

def triangle (w : Bool) (n : ℕ) (j : ℤ) :=
  tile (innerX w n,j+rise w) ∩ (tile (outerX w n,j) ∩ tile (outerX w n,j+1))

variable {w : Bool} {n : ℕ} {l h : ℤ}

theorem outside (w : Bool) (n : ℕ) (l h : ℤ) :
    column w n l h ⊆ (sites n)ᶜ := by
  intro y m
  rw [mem_compl_iff,member,abs_le]
  have e := m.1
  cases w <;> simp only [outerX,Bool.false_eq_true,ite_true,ite_false] at e <;> omega

theorem Run.junction (a : Run w n l h) {z : ℂ}
    (m : z ∈ Arc.joins (sites n) (column w n l h)) :
    z ∈ triangle w n (l-1) ∨ z ∈ triangle w n h := by
  have f := m.1
  rw [frontier_tiles] at f
  obtain ⟨x,inX,tx⟩ := mem_union.mp f.1
  obtain ⟨y,inY,ty⟩ := mem_union.mp m.2.1
  obtain ⟨q,⟨outQ,notQ⟩,tq⟩ := mem_union.mp m.2.2
  have xy := (touching tx ty).resolve_left (fun e => outside _ _ _ _ inY (e ▸ inX))
  have xq := (touching tx tq).resolve_left (fun e => outQ (e ▸ inX))
  have yq := (touching ty tq).resolve_left (fun e => notQ (e ▸ inY))
  have step : q.1 = outerX w n ∧ x.1 = innerX w n ∧
      ((y.2 = l ∧ q.2 = l-1 ∧ x.2 = l-1+rise w) ∨
       (y.2 = h ∧ q.2 = h+1 ∧ x.2 = h+rise w)) := by
    have low := a.low
    have high := a.high
    cases w <;> simp only [mem_compl_iff,member,abs_le,column,Set.mem_ofPred_eq,adjacent,
      abs_eq (by norm_num : (0:ℤ) ≤ 1),outerX,innerX,rise,Bool.false_eq_true,ite_true,ite_false]
      at inX inY outQ notQ xy xq yq low high ⊢ <;> omega
  have site {r : Site} {i j : ℤ} (tx : z ∈ tile r) (e : r.1 = i) (f : r.2 = j) :
      z ∈ tile (i,j) := (show r = (i,j) from Prod.ext e f) ▸ tx
  obtain ⟨u,v,⟨i,j,k⟩|⟨i,j,k⟩⟩ := step
  · left
    exact ⟨site tx v k,site tq u j,
      site ty inY.1 (by omega)⟩
  right
  exact ⟨site tx v k,site ty inY.1 i,
    site tq u j⟩

#print axioms Run.junction
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
