import KiwiLean.S0047.NarrowFlagColumns
import KiwiLean.S0047.NarrowPhysicalWeights
/-! An actual bijection between the consecutively indexed polytabloid
and its split positions. The first hook slots stay in one actual column. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open Slonim
open scoped BigOperators Classical

def slotIndex (rs:List ℕ):(Σk:Fin rs.length,Fin (rs.get k)) ≃ Fin rs.sum where
  toFun p:=slot rs p.1 p.2
  invFun:=packColumns rs (fun k i=>⟨k,i⟩)
  left_inv p:=by cases p with | mk k i=>exact pack_slot rs _ k i
  right_inv p:=by
    let B:=packColumns rs (fun k i=>(⟨k,i⟩:Σk:Fin rs.length,Fin (rs.get k)))
    let g:Fin rs.sum→Fin rs.sum:=fun x=>slot rs (B x).1 (B x).2
    have H:g=id:=by
      apply (pack_columns_equiv rs).injective
      funext k i;change slot rs (B (slot rs k i)).1 (B (slot rs k i)).2=slot rs k i
      unfold B;rw [pack_slot]
    exact congrFun H p

theorem col_slot (rs:List ℕ) (k:Fin rs.length) (i:Fin (rs.get k)):col (enumerate rs (slot rs k i))=k.val:=by
  induction rs with
  | nil=>exact Fin.elim0 k
  | cons a rs ih=>
    induction k using Fin.cases with
    | zero=>
      exact congrArg (col (rs:=a::rs)) (enumerate_left a rs i)
    | succ k=>
      rw [slot_succ]
      exact (congrArg (col (rs:=a::rs)) (enumerate_right a rs (slot rs k i))).trans (congrArg (·+1) (ih k i))

def placeIndex (rs:List ℕ) (v:Fin rs.length→ℕ) (h:∀k,v k=rs.get k):
    (Σk:Fin rs.length,Fin (v k)) ≃ Fin rs.sum :=
  (Equiv.sigmaCongrRight (fun k=>finCongr (h k))).trans (slotIndex rs)

theorem place_col (θ:YoungDiagram) (v:Fin θ.transpose.rowLens.length→ℕ) (h:∀k,v k=θ.transpose.rowLens.get k)
    (k) (i:Fin (v k)):
    ((columnTableau θ) (placeIndex _ v h ⟨k,i⟩)).val.2=k.val:=by
  exact col_slot _ k (finCongr (h k) i)

def unflatten {n:ℕ} {K A:Type*} {v:K→ℕ} (e:(Σk,Fin (v k)) ≃ Fin n):
    (Fin n→A) ≃ (∀k,Fin (v k)→A) where
  toFun f k i:=f (e ⟨k,i⟩)
  invFun g i:=g (e.symm i).1 (e.symm i).2
  left_inv f:=by funext i;change f (e (e.symm i))=f i;rw [e.apply_symm_apply]
  right_inv g:=by
    funext k i
    exact congrArg (fun x:Σl,Fin (v l)=>g x.1 x.2) (e.symm_apply_apply ⟨k,i⟩)

theorem reindex_prod {K G:Type*} [Fintype K] [CommMonoid G] {v:K→ℕ} {n:ℕ}
    (e:(Σk,Fin (v k))≃Fin n) (f:Fin n→G):(∏i,f i)=∏k,∏i,f (e ⟨k,i⟩):=by
  rw [←e.prod_comp f,Fintype.prod_sigma]
theorem reindex_sum {K G:Type*} [Fintype K] [AddCommMonoid G] {v:K→ℕ} {n:ℕ}
    (e:(Σk,Fin (v k))≃Fin n) (f:Fin n→G):(∑i,f i)=∑k,∑i,f (e ⟨k,i⟩):=by
  rw [←e.sum_comp f,Fintype.sum_sigma]

#print axioms place_col
#print axioms slotIndex
end
end KiwiLean.S0047.NarrowGate
