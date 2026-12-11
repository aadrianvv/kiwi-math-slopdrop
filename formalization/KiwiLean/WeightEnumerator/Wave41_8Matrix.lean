import KiwiLean.WeightEnumerator.Wave41_8Reduction
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace KiwiLean.Wave41_8
open scoped BigOperators Matrix
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Rows (I J : Type*) := Unit ⊕ (I ⊕ J)

def unpack (u : Rows I J → Bit) : Msg I J :=
  (u (.inl ()),fun i => u (.inr (.inl i)),fun j => u (.inr (.inr j)))

def unpackL : (Rows I J → Bit) →ₗ[Bit] Msg I J where
  toFun := unpack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem unpack_inj : Function.Injective (unpack (I:=I) (J:=J)) := by
  intro u v h
  funext a
  rcases a with ⟨⟩|(a|a)
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg (fun p : Msg I J => p.2.1) h) a
  · exact congrFun (congrArg (fun p : Msg I J => p.2.2) h) a

variable (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
variable (f : ∀ j,Mask (Fin (w j))) (i : I)

def binaryMatrix (b : Bool) : Matrix (Rows I J) (Columns I w) Bit :=
  fun a => codeword w vars f i b (unpack (Pi.single a 1))

theorem basis_expansion {α : Type*} [Fintype α] [DecidableEq α] (u : Mask α) :
    (∑ a : α,u a • Pi.single a (1:Bit))=u := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ h
    simp [Pi.single_eq_of_ne h.symm]
  · simp

theorem binaryMatrix_vecMul (b : Bool) (u : Rows I J → Bit) :
    u ᵥ* binaryMatrix w vars f i b=codeword w vars f i b (unpack u) := by
  let L : (Rows I J → Bit) →ₗ[Bit] (Columns I w → Bit) :=
    (generator w vars f i b).comp unpackL
  have E := congrArg L (basis_expansion u)
  rw [map_sum] at E
  funext c
  have H := congrFun E c
  rw [Finset.sum_apply] at H
  simp only [map_smul] at H
  exact H

theorem binaryMatrix_full_rank (b : Bool) :
    Function.Injective (fun u => u ᵥ* binaryMatrix w vars f i b) := by
  intro u v h
  change u ᵥ* binaryMatrix w vars f i b = v ᵥ* binaryMatrix w vars f i b at h
  rw [binaryMatrix_vecMul,binaryMatrix_vecMul] at h
  exact unpack_inj (codeword_inj w vars f i b h)

omit [Fintype I] in
theorem binaryMatrix_columns_agree (a : Rows I J) (c : Columns I w)
    (hc : c ≠ .inr (.inr ())) :
    binaryMatrix w vars f i false a c=binaryMatrix w vars f i true a c :=
  same_except_last w vars f i _ _ hc

omit [Fintype I] in
theorem binaryMatrix_last_column_differs :
    binaryMatrix w vars f i false (.inl ()) (.inr (.inr ())) ≠
      binaryMatrix w vars f i true (.inl ()) (.inr (.inr ())) := by
  classical
  have eI (a : I) : unpack (I:=I) (J:=J) (Pi.single (.inl ()) 1) |>.2.1 a = 0 := by
    change Pi.single (M:=fun _ : Rows I J => Bit) (.inl ()) 1 (.inr (.inl a))=0
    simp
  have eJ (a : J) : unpack (I:=I) (J:=J) (Pi.single (.inl ()) 1) |>.2.2 a = 0 := by
    change Pi.single (M:=fun _ : Rows I J => Bit) (.inl ()) 1 (.inr (.inr a))=0
    simp
  have eh : (unpack (I:=I) (J:=J) (Pi.single (.inl ()) 1)).1=1 := by
    change Pi.single (M:=fun _ : Rows I J => Bit) (.inl ()) 1 (.inl ())=1
    simp
  simp [binaryMatrix,codeword,selectBit,eI,eJ,eh,show (0:Bit)≠1 by decide]

#print axioms binaryMatrix_vecMul
#print axioms binaryMatrix_last_column_differs
end
end KiwiLean.Wave41_8
