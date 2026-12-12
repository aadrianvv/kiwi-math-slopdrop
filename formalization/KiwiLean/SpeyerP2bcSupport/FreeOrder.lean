module

public import KiwiLean.SpeyerP2bcSupport.FreeExtension

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure
open scoped Classical
variable {n : ℕ}

noncomputable def insertFreeOrder (s : FinOrder n) (j : Fin (n+1)) : FinOrder (n+1) :=
  Equiv.ofBijective (Fin.insertNth j (Fin.last n) (Fin.castSucc ∘ s)) (by
    apply Finite.injective_iff_bijective.mp
    intro a b h
    induction a using Fin.succAboveCases j <;> induction b using Fin.succAboveCases j
    · rfl
    · simp [Function.comp_def] at h
      exact ((Fin.castSucc_ne_last _).symm h).elim
    · simp [Function.comp_def] at h
    · simp only [Fin.insertNth_apply_succAbove,Function.comp_apply] at h
      rw [s.injective (Fin.castSucc_injective _ h)])

@[simp] theorem insertFreeOrder_at (s : FinOrder n) (j : Fin (n+1)) :
    insertFreeOrder s j j = Fin.last n := by
  change @Fin.insertNth n (fun _ => Fin (n+1)) j (Fin.last n) (Fin.castSucc ∘ s) j = _
  exact @Fin.insertNth_apply_same n (fun _ => Fin (n+1)) _ _ _

@[simp] theorem insertFreeOrder_skip (s : FinOrder n) (j : Fin (n+1)) (k : Fin n) :
    insertFreeOrder s j (j.succAbove k) = (s k).castSucc := by
  change @Fin.insertNth n (fun _ => Fin (n+1)) j (Fin.last n) (Fin.castSucc ∘ s) (j.succAbove k) = _
  exact @Fin.insertNth_apply_succAbove n (fun _ => Fin (n+1)) _ _ _ _

noncomputable def removeFreeOrder (t : FinOrder (n+1)) : FinOrder n :=
  let j := t.symm (Fin.last n)
  (finSuccAboveEquiv j).trans
    ((t.subtypeEquiv (fun i => show i ≠ j ↔ t i ≠ Fin.last n from by
      exact not_congr t.eq_symm_apply)).trans (finSuccAboveEquiv (Fin.last n)).symm)

theorem removeFreeOrder_skip (t : FinOrder (n+1)) (k : Fin n) :
    (removeFreeOrder t k).castSucc = t ((t.symm (Fin.last n)).succAbove k) := by
  let j := t.symm (Fin.last n)
  let a : {x : Fin (n+1) // x ≠ Fin.last n} :=
    ⟨t (j.succAbove k), (not_congr t.eq_symm_apply).mp (Fin.succAbove_ne _ _)⟩
  have H := congrArg Subtype.val ((finSuccAboveEquiv (Fin.last n)).apply_symm_apply a)
  change (Fin.last n).succAbove (removeFreeOrder t k) = _
    at H
  simpa only [Fin.succAbove_last_apply] using H

theorem insert_remove_free_order (t : FinOrder (n+1)) :
    insertFreeOrder (removeFreeOrder t) (t.symm (Fin.last n)) = t := by
  let j := t.symm (Fin.last n)
  apply Equiv.ext
  intro a
  change insertFreeOrder (removeFreeOrder t) j a = _
  induction a using Fin.succAboveCases j with
  | x => rw [insertFreeOrder_at]; exact (t.apply_symm_apply _).symm
  | p k => rw [insertFreeOrder_skip,removeFreeOrder_skip]

noncomputable def freeOrderEquiv : FinOrder n × Fin (n+1) ≃ FinOrder (n+1) where
  toFun q := insertFreeOrder q.1 q.2
  invFun t := (removeFreeOrder t,t.symm (Fin.last n))
  left_inv := by
    rintro ⟨s,j⟩
    have H : (insertFreeOrder s j).symm (Fin.last n) = j :=
      (insertFreeOrder s j).symm_apply_eq.mpr (insertFreeOrder_at s j).symm
    apply Prod.ext _ H
    apply Equiv.ext
    intro k
    change removeFreeOrder (insertFreeOrder s j) k = s k
    apply Fin.castSucc_injective _
    rw [removeFreeOrder_skip,H,insertFreeOrder_skip]
  right_inv := insert_remove_free_order

#print axioms freeOrderEquiv
end KiwiLean.Speyer.Structure.Cells
