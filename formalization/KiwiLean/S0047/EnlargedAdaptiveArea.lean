import OAI.RepresentationTheory.Saxl.DominatedSupport
import Mathlib.Tactic
/-! The linked prefix exclusion for a Young diagram, directly from the
exact Ferrers corner identity and the antitonicity of its row lengths.
No enumeration of diagrams or original-source lemma is assumed. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma last_row_bound (μ:YoungDiagram) (d:ℕ):d*μ.rowLen d≤rowPrefix μ d:=by
  calc d*μ.rowLen d = ∑ _ ∈ range d, μ.rowLen d := by simp
       _ ≤ _ := Finset.sum_le_sum (fun i hi=>μ.rowLen_anti i d (Nat.le_of_lt (Finset.mem_range.mp hi)))

lemma prefix_weight_antitone (μ:YoungDiagram) (d h:ℕ) (H:d≤h):
    d*rowPrefix μ h≤h*rowPrefix μ d:=by
  induction h,H using Nat.le_induction with
  | base=>rfl
  | succ h H I=>
    have a:=Nat.mul_le_mul_left d (μ.rowLen_anti d h H)
    have b:=last_row_bound μ d
    rw [rowPrefix_succ,Nat.mul_add,Nat.add_mul,Nat.one_mul];omega

theorem linked_prefix_area (μ:YoungDiagram) (d q:ℕ):
    μ.card≤rowPrefix μ d+rowPrefix μ.transpose q ∨
    d*q*μ.card≤rowPrefix μ d*rowPrefix μ.transpose q:=by
  let h:=μ.colLen q;let W:=rowPrefix μ d;let S:=rowPrefix μ.transpose q
  have E:S+rowPrefix μ h=μ.card+h*q:=corner_equality μ q
  by_cases H:h≤d
  · have L:=rowPrefix_mono μ H
    change μ.card≤W+S ∨ _
    dsimp only [W];omega
  · have col:(d,q)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by change d<h;omega)
    have row:q<μ.rowLen d:=YoungDiagram.mem_iff_lt_rowLen.mp col
    have rr:d*q≤W:=(Nat.mul_le_mul_left d row.le).trans (last_row_bound μ d)
    let T:=W-d*q
    have sub:T+d*q=W:=Nat.sub_add_cancel rr
    have A:=prefix_weight_antitone μ d h (by omega)
    change d*rowPrefix μ h≤h*W at A
    have c:q*h≤S:=by
      have R:=last_row_bound μ.transpose q
      simpa only [YoungDiagram.rowLen_transpose] using R
    have P:d*μ.card≤d*S+h*T:=by
      have X:=congrArg (d*·) E
      rw [←sub] at A
      nlinarith only [X,A]
    have Q:=Nat.mul_le_mul_right q P
    have R:=Nat.mul_le_mul_right T c
    right;change d*q*μ.card≤W*S
    rw [←sub]
    nlinarith only [Q,R]

#print axioms linked_prefix_area
end
end KiwiLean.S0047.Marked
