import KiwiLean.WeightEnumerator.Wave41_8Weights

namespace KiwiLean.Wave41_8
open scoped BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J]

abbrev Msg (I J : Type*) := Bit × Mask I × Mask J
abbrev Columns {J : Type*} (I : Type*) (w : J → ℕ) :=
  (Unit ⊕ ((I ⊕ J)×Bit)) ⊕ ((Σ j : J, Block (Fin (w j))) ⊕ Unit)

def bitConcat (m : Msg I J) : Mask (I⊕J) := Sum.elim m.2.1 m.2.2

def baseColumns (m : Msg I J) : (Unit ⊕ ((I⊕J)×Bit)) → Bit :=
  Sum.elim (fun _ => m.1) (fun v => bitConcat m v.1+v.2*m.1)

def selectBit (i : I) (m : Msg I J) : Bit := m.2.1 i+∑ j : J,m.2.2 j

def codeword (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (falseWord : ∀ j,Mask (Fin (w j))) (i : I) (flipped : Bool)
    (m : Msg I J) : Columns I w → Bit :=
  Sum.elim (baseColumns m) (Sum.elim
    (fun j => clauseEval (falseWord j.1) (m.2.1 ∘ vars j.1) m.1 (m.2.2 j.1) j.2)
    (fun _ => selectBit i m + (if flipped then m.1 else 0)))

omit [Fintype I] in
theorem codeword_inj (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (f : ∀ j,Mask (Fin (w j))) (i : I) (g : Bool) :
    Function.Injective (codeword w vars f i g) := by
  intro m n e
  have H := congrFun e (.inl (.inl ()))
  apply Prod.ext H
  apply Prod.ext
  · funext i
    have H := congrFun e (.inl (.inr (.inl i,0)))
    simpa [codeword,baseColumns,bitConcat] using H
  · funext j
    have H := congrFun e (.inl (.inr (.inr j,0)))
    simpa [codeword,baseColumns,bitConcat] using H

theorem clause_add {α : Type*} [Fintype α] (f u v : Mask α)
    (h h' y y' : Bit) (c : Block α) :
    clauseEval f (u+v) (h+h') (y+y') c = clauseEval f u h y c+clauseEval f v h' y' c := by
  cases c <;> simp only [clauseEval,dot_add,add_mul]; abel

omit [Fintype I] in
theorem codeword_add (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (f : ∀ j,Mask (Fin (w j))) (i : I) (g : Bool) (m n : Msg I J) :
    codeword w vars f i g (m+n)=codeword w vars f i g m+codeword w vars f i g n := by
  funext c
  rcases c with (c|c)
  · rcases c with (c|⟨c,b⟩)
    · rfl
    · rcases c with (x|y) <;>
        simp [codeword,baseColumns,bitConcat,mul_add] <;> abel
  · rcases c with (⟨j,s⟩|c)
    · exact clause_add _ _ _ _ _ _ _ _
    · cases g <;> simp [codeword,selectBit,Finset.sum_add_distrib] <;> abel

noncomputable def generator (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (f : ∀ j,Mask (Fin (w j))) (i : I) (g : Bool) :
    Msg I J →ₗ[Bit] (Columns I w → Bit) where
  toFun := codeword w vars f i g
  map_add' := codeword_add w vars f i g
  map_smul' c m := by
    rcases bit_zero_or_one c with rfl|rfl
    · simp only [zero_smul,RingHom.id_apply]
      have h := codeword_add w vars f i g 0 0
      rw [add_zero] at h
      exact add_left_cancel (a:=codeword w vars f i g 0) (by simpa only [add_zero] using h.symm)
    · simp

omit [Fintype I] in
theorem same_except_last (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (f : ∀ j,Mask (Fin (w j))) (i : I) (m : Msg I J)
    (c : Columns I w) (hc : c ≠ .inr (.inr ())) :
    codeword w vars f i false m c=codeword w vars f i true m c := by
  rcases c with a|b
  · rfl
  · rcases b with b|⟨⟩
    · rfl
    · exact (hc rfl).elim

theorem codeword_weight (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
    (f : ∀ j,Mask (Fin (w j))) (i : I) (g : Bool) (m : Msg I J) :
    weight (codeword w vars f i g m) =
      weight (baseColumns m) + (∑ j : J,weight (clauseEval (f j) (m.2.1 ∘ vars j) m.1 (m.2.2 j))) +
        (selectBit i m+(if g then m.1 else 0)).val := by
  unfold codeword
  rw [weight_sum,weight_sum,weight_sigma (fun j c => clauseEval (f j) (m.2.1 ∘ vars j) m.1 (m.2.2 j) c),
    weight_unit,add_assoc]

#print axioms generator
#print axioms codeword_weight
end KiwiLean.Wave41_8
