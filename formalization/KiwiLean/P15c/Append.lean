module

public import KiwiLean.P15c.Blocks
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Generating matrices of a digital sequence and the extra coordinate
encoding the input index, §5. Input positions count from zero at the least
significant digit. Output positions count from one. -/

@[expose] public section
namespace KiwiLean.P15c
open Finset Module
noncomputable section

variable {F : Type} [Field F] {d : ℕ}

/-- The first `m` columns of each generating matrix. -/
def seqForms (C : Fin d → ℕ → ℕ → F) (m : ℕ) (j : Fin d) (r : ℕ) :
    Dual F (Fin m → F) :=
  ∑ l : Fin m, C j r l.val • (LinearMap.proj l : Dual F (Fin m → F))

@[simp] theorem seqForms_apply (C : Fin d → ℕ → ℕ → F) (m : ℕ) (j : Fin d)
    (r : ℕ) (x : Fin m → F) :
    seqForms C m j r x = ∑ l : Fin m, C j r l.val * x l := by
  simp [seqForms, LinearMap.sum_apply]

/-- The extra coordinate reads the highest input digits first. -/
def highForm (F : Type) [Field F] (m r : ℕ) : Dual F (Fin m → F) :=
  if h : 1 ≤ r ∧ r ≤ m then LinearMap.proj ⟨m-r, by omega⟩ else 0

@[simp] theorem highForm_apply (F : Type) [Field F] {m r : ℕ}
    (hr : 1 ≤ r) (hm : r ≤ m) (x : Fin m → F) :
    highForm F m r x = x ⟨m-r, by omega⟩ := by
  rw [highForm, dite_eq_left ⟨hr, hm⟩]
  rfl

/-- Adjoin the index coordinate to the `d` sequence coordinates. -/
def appendedForms (C : Fin d → ℕ → ℕ → F) (m : ℕ) :
    Fin (d+1) → ℕ → Dual F (Fin m → F) :=
  Fin.snoc (seqForms C m) (highForm F m)

@[simp] theorem appendedForms_last (C : Fin d → ℕ → ℕ → F) (m : ℕ) :
    appendedForms C m (Fin.last d) = highForm F m := Fin.snoc_last _ _

@[simp] theorem appendedForms_castSucc (C : Fin d → ℕ → ℕ → F) (m : ℕ) (j : Fin d) :
    appendedForms C m j.castSucc = seqForms C m j := Fin.snoc_castSucc _ _ j

end
end KiwiLean.P15c
