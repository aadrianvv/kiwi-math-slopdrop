import KiwiLean.P6b.ExactWords
import KiwiLean.P6b.ExactWordDescription

/-! Extend a finite family by zero outside its index range. No arbitrary
extra slots appear. Both the color and the slot number are preserved. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6b.ExactWordInversion
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

def zeroSizes (m : Fin k → ℕ) (a : ℕ) := if h : a < k then m ⟨a,h⟩ else 0

@[simp] theorem zeroSizes_val (m : Fin k → ℕ) (i : Fin k) : zeroSizes m i.val = m i := by
  simp [zeroSizes,i.isLt]

theorem zeroSizes_off (m : Fin k → ℕ) (a : ℕ) (ha : k ≤ a) : zeroSizes m a = 0 := by
  simp [zeroSizes,ha.not_gt]

theorem slot_bound (x : Slot (zeroSizes m)) : x.1 < k := by
  by_contra! h
  exact Nat.not_lt_zero _ (x.2.isLt.trans_eq (zeroSizes_off m _ h))

def zeroSlots (m : Fin k → ℕ) : Blocks m ≃ Slot (zeroSizes m) where
  toFun x := ⟨x.1.val,⟨x.2.val,by rw [zeroSizes_val]; exact x.2.isLt⟩⟩
  invFun x := ⟨⟨x.1,slot_bound x⟩,⟨x.2.val,by
    have hh := x.2.isLt
    rw [← zeroSizes_val m ⟨x.1,slot_bound x⟩]
    exact hh⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem zeroSlots_fst (x : Blocks m) : (zeroSlots m x).1 = x.1.val := rfl
@[simp] theorem zeroSlots_snd (x : Blocks m) : (zeroSlots m x).2.val = x.2.val := rfl
@[simp] theorem zeroSlots_inv_fst (x : Slot (zeroSizes m)) :
    ((zeroSlots m).symm x).1.val = x.1 := rfl
@[simp] theorem zeroSlots_inv_snd (x : Slot (zeroSizes m)) :
    ((zeroSlots m).symm x).2.val = x.2.val := rfl

def wide (w : Blocks m ≃ Fin n) : Slot (zeroSizes m) ≃ Fin n := (zeroSlots m).symm.trans w

@[simp] theorem wide_apply (w : Blocks m ≃ Fin n) (x : Blocks m) :
    wide w (zeroSlots m x) = w x := by simp only [wide,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem wide_injective : Function.Injective (wide (m := m) (n := n)) := by
  intro u w he
  apply Equiv.ext
  intro x
  exact (wide_apply u x).symm.trans ((congrArg (fun z : Slot (zeroSizes m) ≃ Fin n ↦
    z (zeroSlots m x)) he).trans (wide_apply w x))

theorem wide_inv (w : Blocks m ≃ Fin n) (x y : Blocks m) :
    Inv (wide w) (zeroSlots m x) (zeroSlots m y) ↔ x.1 < y.1 ∧ w y < w x := by
  simp only [ExactWordInversion.Inv,zeroSlots_fst,wide_apply,Fin.lt_def]

theorem wide_respects (w : Blocks m ≃ Fin n)
    (h : ∀ a, StrictMono (fun i : Fin (m a) ↦ w ⟨a,i⟩)) : respects (wide w) := by
  intro a i j hij
  let x : Fin k := ⟨a,slot_bound (m := m) ⟨a,i⟩⟩
  have hi : i.val < m x := by rw [← zeroSizes_val m x]; exact i.isLt
  have hj : j.val < m x := by rw [← zeroSizes_val m x]; exact j.isLt
  have h₀ : (⟨i.val,hi⟩ : Fin (m x)) < ⟨j.val,hj⟩ := Fin.lt_def.mpr (Fin.lt_def.mp hij)
  exact h x h₀

theorem wide_sorted {w : Fin n → Fin k} (hw : w ∈ words (Fin n) m) :
    respects (wide (sorted hw)) := wide_respects _ (sorted_strict hw)

#print axioms zeroSlots
#print axioms wide_respects
#print axioms wide_sorted
end
end KiwiLean.P6b.Exact
