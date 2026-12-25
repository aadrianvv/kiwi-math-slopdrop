import KiwiLean.S0047.EnlargedTileTemplate
import KiwiLean.S0047.EnlargedAdaptiveExactCorner
/-! An integral, pointwise lower envelope for the columns left by the two
width crossings at index twelve. Only the exact Ferrers area identity,
monotonicity and two rows of data are needed. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Marked
def capTwo (a:ℕ):ℕ:=if a=0 then 0 else if a=1 then 18 else 22+(a-2)*11
def soundEnvelope (r q:ℕ) (lo:List ℕ):Prop :=
  ∀ j:Fin lo.length, if j.val<4 then lo.get j ≤ q else
    ∀ a:Fin (lo.get j), (2*r+19)+(j.val-4)*q+capTwo a.val < 78+2*r+a.val*j.val
instance (r q:ℕ) (lo:List ℕ):Decidable (soundEnvelope r q lo):=by unfold soundEnvelope;infer_instance

private lemma limited_columns (μ:YoungDiagram) {j A q:ℕ} (H:4≤j)
    (Q:μ.colLen 3=q) (cap:rowPrefix μ.transpose 4≤A):
    rowPrefix μ.transpose j≤A+(j-4)*q:=by
  induction j,H using Nat.le_induction with
  | base=>simpa using cap
  | succ k h ih=>
    have L:μ.colLen k≤q:=Q ▸ μ.colLen_anti 3 k (by omega)
    rw [rowPrefix_succ,YoungDiagram.rowLen_transpose,show k+1-4=(k-4)+1 by omega,Nat.add_one_mul];omega

private lemma limited_rows (μ:YoungDiagram) {q:ℕ} (Q:μ.colLen 3=q) (qp:2≤q)
    (cut:rowPrefix μ 2≤22) (a:ℕ):
    rowPrefix μ a≤capTwo a:=by
  have E:(1,3)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have last:=YoungDiagram.mem_iff_lt_rowLen.mp E
  obtain rfl|ap:=a.eq_zero_or_pos
  · simp [capTwo,rowPrefix]
  by_cases one:a=1
  · subst a
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at cut ⊢
    change μ.rowLen 0≤18
    omega
  · simpa only [capTwo,ite_eq_right (Nat.ne_of_gt ap),ite_eq_right one,show 22/2=11 by decide] using row_growth (by decide:0<2) cut _

theorem actual_envelope {μ:YoungDiagram} {r q:ℕ} {lo:List ℕ}
    (area:μ.card=78+2*r) (head:rowPrefix μ.transpose 4≤2*r+19)
    (cols:μ.colLen 3=q) (qp:2≤q) (cut:rowPrefix μ 2≤22)
    (good:soundEnvelope r q lo):prefixFits μ lo:=by
  intro i hi
  have G:=good ⟨i,hi⟩
  by_cases I:i<4
  · rw [ite_eq_left I] at G
    exact G.trans (cols ▸ μ.colLen_anti i 3 (by omega))
  · rw [ite_eq_right I] at G
    by_contra! h
    let a:=μ.colLen i
    have X:=G ⟨a,h⟩
    have A:=limited_columns μ (by omega:4 ≤ i) cols head
    have B:=limited_rows μ cols qp cut a
    have E:=corner_equality μ i
    dsimp only [Fin.val_mk] at X
    change rowPrefix μ.transpose i+rowPrefix μ a=μ.card+a*i at E
    omega
#print axioms actual_envelope
end
end KiwiLean.S0047.Adaptive
