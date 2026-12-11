module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
variable {n : ℕ}

abbrev FinOrder (n : ℕ) := Equiv.Perm (Fin n)

def atPos (s : FinOrder n) (i : Fin n) : ℕ := (s.symm i).val

def adjacent (s : FinOrder n) (i j : Fin n) : Prop :=
  atPos s i + 1 = atPos s j ∨ atPos s j + 1 = atPos s i

def flipOrder (s : FinOrder n) (i j : Fin n) : FinOrder n := Equiv.swap i j * s

theorem flipOrder_apply (s : FinOrder n) (i j k : Fin n) :
    flipOrder s i j k = Equiv.swap i j (s k) := rfl

theorem flipOrder_pos (s : FinOrder n) (i j k : Fin n) :
    atPos (flipOrder s i j) k = atPos s (Equiv.swap i j k) := by
  unfold atPos flipOrder
  change (((Equiv.swap i j * s)⁻¹) k).val = _
  rw [mul_inv_rev,Equiv.Perm.mul_apply,Equiv.swap_inv]
  rfl

theorem flipOrder_involutive (i j : Fin n) : Function.Involutive (fun s : FinOrder n => flipOrder s i j) := by
  intro s
  ext k
  simp [flipOrder_apply]

theorem flipOrder_adjacent (s : FinOrder n) (i j : Fin n) :
    adjacent (flipOrder s i j) i j ↔ adjacent s i j := by
  simp only [adjacent,flipOrder_pos,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact or_comm

noncomputable def swapWhenAdjacent (i j : Fin n) (s : FinOrder n) : FinOrder n :=
  @ite (FinOrder n) (adjacent s i j) (Classical.propDecidable _) (flipOrder s i j) s

theorem swapWhenAdjacent_of_adjacent (i j : Fin n) (s : FinOrder n) (h : adjacent s i j) :
    swapWhenAdjacent i j s = flipOrder s i j := by simp [swapWhenAdjacent,h]

theorem swapWhenAdjacent_of_not_adjacent (i j : Fin n) (s : FinOrder n) (h : ¬adjacent s i j) :
    swapWhenAdjacent i j s = s := by simp [swapWhenAdjacent,h]

noncomputable def adjacentSwap (i j : Fin n) : FinOrder n ≃ FinOrder n :=
  Function.Involutive.toPerm (swapWhenAdjacent i j) (by
    intro s
    by_cases h : adjacent s i j
    · rw [swapWhenAdjacent_of_adjacent i j s h,
        swapWhenAdjacent_of_adjacent i j _ ((flipOrder_adjacent s i j).mpr h)]
      exact flipOrder_involutive i j s
    · repeat rw [swapWhenAdjacent_of_not_adjacent i j s h])

def orderPrefixSet (s : FinOrder n) (k : ℕ) : Set (Fin n) :=
  {v | atPos s v < k}

theorem orderPrefix_flip_of_outside (s : FinOrder n) (i j : Fin n) (k : ℕ)
    (hk : atPos s i < k ↔ atPos s j < k) :
    orderPrefixSet (flipOrder s i j) k = orderPrefixSet s k := by
  ext v
  change atPos (flipOrder s i j) v < k ↔ atPos s v < k
  rw [flipOrder_pos]
  by_cases hv : v=i
  · subst v
    rw [Equiv.swap_apply_left]
    exact hk.symm
  by_cases hv' : v=j
  · subst v
    rw [Equiv.swap_apply_right]
    exact hk
  · rw [Equiv.swap_apply_of_ne_of_ne hv hv']

theorem orderPrefix_flip_near (s : FinOrder n) {i j : Fin n}
    (h : atPos s i + 1 = atPos s j) (k : ℕ) (hk : k ≠ atPos s j) :
    orderPrefixSet (flipOrder s i j) k = orderPrefixSet s k := by
  apply orderPrefix_flip_of_outside
  omega

#print axioms adjacentSwap
#print axioms orderPrefix_flip_near
end KiwiLean.Speyer.Structure
