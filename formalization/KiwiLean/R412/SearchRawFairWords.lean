import KiwiLean.R412.SearchBitBorrow
import KiwiLean.R412.UniformCount

/-! Leaf of the random input: the actual little-endian bit field is read
in natural order. Uniformity follows from fixed-width binary uniqueness,
not an arbitrary permutation between two finite sets of equal size. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open PrivateGrid
abbrev CoinField (w : ℕ) := Fin w→Bool

def fieldNat {w : ℕ} (a : CoinField w) : Fin (2^w) :=
  ⟨value (List.ofFn a),by simpa using value_small (List.ofFn a)⟩

theorem digits_injective (a b : Word) (len : a.length=b.length) (h : value a=value b) : a=b := by
  induction a generalizing b with
  | nil=>cases b <;> simp_all
  | cons x a ih=>
    cases b with
    | nil=>simp at len
    | cons y b=>
      have ll : a.length=b.length := by simpa using len
      cases x <;> cases y <;> change _+2*value a=_+2*value b at h
      all_goals first | exact congrArg (List.cons _) (ih b ll (by simp [Bool.toNat] at h; omega))
                      | simp [Bool.toNat] at h; omega

theorem fieldNat_injective (w : ℕ) : Function.Injective (@fieldNat w) := by
  intro a b h
  have E:=digits_injective (List.ofFn a) (List.ofFn b) (by simp) (congrArg Fin.val h)
  simpa using E

noncomputable def fieldEquiv (w : ℕ) : CoinField w ≃ Fin (2^w) :=
  Equiv.ofBijective fieldNat ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fieldNat_injective w,by simp [CoinField]⟩)

theorem fieldEquiv_val (w : ℕ) (u : CoinField w) : (fieldEquiv w u).val=value (List.ofFn u) := rfl

theorem prob_transport {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β→Prop) :
    prob (fun u=>P (e u))=prob P := by
  classical
  rw [prob_indicator,prob_indicator,Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (by simp)

noncomputable def repeatField {α β : Type*} (e : α≃β) (ι : Type*) : (ι→α)≃(ι→β) :=
  (Equiv.refl ι).arrowCongr e

theorem repeatField_read {α β : Type*} (e : α≃β) (ι : Type*) (x : ι→α) (i : ι) :
    repeatField e ι x i=e (x i) := rfl

#print axioms fieldNat_injective
#print axioms prob_transport
end KiwiLean.R412.BitWork
