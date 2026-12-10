module
public import KiwiLean.P3aFiber
public import Mathlib.Logic.Equiv.Prod

/-! Independent digit slots combine into one common set for every weight. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset
variable {σ ι : Type*} [Fintype σ] [Fintype ι]
variable (mix : (σ → ℕ) ≃ ℕ) (S : σ → Set ℕ)

/-- The common set with the prescribed restrictions in each digit slot. -/
def mixedSet : Set ℕ := {a | ∀ s, mix.symm a s ∈ S s}

def mixedInputs : Inputs (mixedSet mix S) ι ≃ (∀ s, Inputs (S s) ι) where
  toFun x s := ⟨fun i => mix.symm (x.val i) s, fun i => x.property i s⟩
  invFun y := ⟨fun i => mix (fun s => (y s).val i), fun i s => by
    simpa only [Equiv.symm_apply_apply] using (y s).property i⟩
  left_inv x := Subtype.ext (funext fun i => mix.apply_symm_apply (x.val i))
  right_inv y := funext fun s => Subtype.ext (funext fun i => by
    exact congrFun (mix.symm_apply_apply (fun t => (y t).val i)) s)

variable {E : σ → Type*} (split : ∀ s, Inputs (S s) ι ≃ ℕ × E s)

def mixedSplit : Inputs (mixedSet mix S) ι ≃ ℕ × (∀ s, E s) :=
  (mixedInputs mix S).trans ((Equiv.piCongrRight split).trans
    ((Equiv.arrowProdEquivProdArrow σ (fun _ => ℕ) E).trans (Equiv.prodCongr mix (Equiv.refl _))))

theorem mixedSplit_sum (w : ι → ℕ) (place : σ → ℕ) (val : σ → ℕ → ℕ)
    (cost : ∀ s, E s → ℕ)
    (hmix : ∀ t, mix t = ∑ s, place s * val s (t s))
    (hslot : ∀ s (x : Inputs (S s) ι),
      ∑ i, w i * val s (x.val i) = val s ((split s x).1) + cost s ((split s x).2))
    (x : Inputs (mixedSet mix S) ι) :
    ∑ i, w i * x.val i = (mixedSplit mix S split x).1 +
      ∑ s, place s * cost s ((mixedSplit mix S split x).2 s) := by
  let y := mixedInputs mix S x
  have hx (i : ι) : x.val i = ∑ s, place s * val s ((y s).val i) := by
    simpa [y, mixedInputs] using hmix (mix.symm (x.val i))
  calc
    _ = ∑ i, ∑ s, place s * (w i * val s ((y s).val i)) := by
      apply sum_congr rfl
      intro i _
      conv_lhs => rw [hx i, mul_sum]
      apply sum_congr rfl
      intro s _
      ac_rfl
    _ = ∑ s, place s * (∑ i, w i * val s ((y s).val i)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = (∑ s, place s * val s ((split s (y s)).1)) + ∑ s, place s * cost s ((split s (y s)).2) := by
      simp only [hslot, mul_add, sum_add_distrib]
    _ = _ := by
      change _ = mix (fun s => (split s (y s)).1) + _
      rw [hmix]
      rfl

end KiwiLean.P3a
