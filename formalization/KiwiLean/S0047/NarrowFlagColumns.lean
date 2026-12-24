import KiwiLean.S0047.NarrowVandermonde
/-! Evaluate the actual ordered-column Specht polynomial by its ordered flags. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns Matrix

def slot : (rs : List ℕ) → (k : Fin rs.length) → Fin (rs.get k) → Fin rs.sum
  | [],k => Fin.elim0 k
  | r::rs,k => Fin.cases (fun i=>Fin.castAdd rs.sum i) (fun k i=>Fin.natAdd r (slot rs k i)) k
@[simp] lemma slot_zero (r : ℕ) (rs : List ℕ) (i : Fin r) : slot (r::rs) 0 i=Fin.castAdd rs.sum i := rfl
@[simp] lemma slot_succ (r : ℕ) (rs : List ℕ) (k : Fin rs.length) (i : Fin (rs.get k)) : slot (r::rs) k.succ i=Fin.natAdd r (slot rs k i) := rfl

def packColumns {α : Type*} : (rs : List ℕ) → ((k:Fin rs.length) → Fin (rs.get k) → α) → (Fin rs.sum → α)
  | [],_ => Fin.elim0
  | _r::rs,F => Fin.append (F 0) (packColumns rs (fun k=>F k.succ))
@[simp] theorem pack_slot {α : Type*} (rs : List ℕ) (F : (k : Fin rs.length) → Fin (rs.get k)→α) (k i) :
    packColumns rs F (slot rs k i)=F k i := by
  induction rs with
  | nil => exact Fin.elim0 k
  | cons r rs ih => induction k using Fin.cases with
    | zero => exact Fin.append_left _ _ _
    | succ k => rw [slot_succ,packColumns]; exact (Fin.append_right (m:=r) (n:=rs.sum) _ _ _).trans (ih _ k i)

def pack_columns_equiv {α : Type*} (rs : List ℕ) : (Fin rs.sum→α) ≃ ((k:Fin rs.length)→Fin (rs.get k)→α) where
  toFun w k i := w (slot rs k i)
  invFun := packColumns rs
  right_inv F := by funext k i; exact pack_slot rs F k i
  left_inv w := by
    induction rs with
    | nil => funext i; exact Fin.elim0 i
    | cons r rs ih =>
      change Fin.append (fun i=>w (Fin.castAdd rs.sum i)) (packColumns rs (fun k i=>w (Fin.natAdd r (slot rs k i))))=w
      rw [ih (fun i=>w (Fin.natAdd r i))]; exact Fin.append_castAdd_natAdd (m:=r) (n:=rs.sum) (f:=w)

lemma flag_blocks_value {d : ℕ} (a : Fin d→ℝ) (rs : List ℕ) (w : Fin rs.sum→Fin d) :
    blocks rs (powerLetters a) w=((∏ k : Fin rs.length,(vandermonde (fun i=>a (w (slot rs k i)))).det : ℝ):ℂ) := by
  induction rs with
  | nil => simp [blocks_nil]
  | cons r rs ih =>
    rw [blocks_cons]
    change wedge r (powerLetters a) (fun i=>w (Fin.castAdd rs.sum i)) * blocks rs (powerLetters a) (fun i=>w (Fin.natAdd r i))=_
    rw [wedge_power_real,ih]; erw [Fin.prod_univ_succ]; push_cast; rfl

lemma flag_polytabloid_value {d : ℕ} (a : Fin d→ℝ) (μ : YoungDiagram) (w : Fin μ.transpose.rowLens.sum→Fin d) :
    wordMap (fun i c=>powerLetters a i.val c) (polytabloid (columnTableau μ)) w=
      ((∏ k : Fin μ.transpose.rowLens.length,(vandermonde (fun i=>a (w (slot μ.transpose.rowLens k i)))).det : ℝ):ℂ) := by
  have E := mapped_placed (toYoung μ) (fun _=>rfl) (fun _ _=>Iff.rfl) (powerLetters a)
  rw [show wordMap (fun i c=>powerLetters a i.val c) (polytabloid (columnTableau μ))=blocks μ.transpose.rowLens (powerLetters a) from E]
  exact flag_blocks_value a μ.transpose.rowLens w
#print axioms flag_polytabloid_value
end
end KiwiLean.S0047.Slonim
