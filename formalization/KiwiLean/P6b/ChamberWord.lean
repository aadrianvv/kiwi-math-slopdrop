import Mathlib

/-! A merge of k weakly increasing lists of length t. The color word
alone determines the interleaving; ties in values do not require a
factorial correction. -/
namespace KiwiLean.P6b.Chamber
open Finset
noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

abbrev Merge (I : Type) [Fintype I] (t : ℕ) :=
  Fin (Fintype.card I * t) ≃ (I × Fin t)

def Stable (e : Merge I t) : Prop :=
  ∀ i : I, StrictMono (fun j : Fin t ↦ e.symm (i,j))

def colors (e : Merge I t) : Fin (Fintype.card I * t) → I :=
  fun i ↦ (e i).1

/-- Stable merge by sorting first by value and second by within-row rank. -/
theorem merge_exists (f : I → Fin t → ℕ) (hf : ∀ i, Monotone (f i)) :
    ∃ e : Merge I t, Stable e ∧ Monotone (fun j ↦ f (e j).1 (e j).2) := by
  let base : Merge I t := (Fintype.equivFinOfCardEq
    (show Fintype.card (I × Fin t) = Fintype.card I * t by simp)).symm
  let key (p : I × Fin t) := f p.1 p.2 * (t+1) + p.2.val
  let e := (Tuple.sort (key ∘ base)).trans base
  have he : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ base)
  have by_value {p q : I × Fin t} (h : f p.1 p.2 < f q.1 q.2) : key p < key q := by
    have H := Nat.mul_le_mul_right (t+1) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at H
    have hp := p.2.isLt
    dsimp only [key]
    omega
  refine ⟨e,?_,?_⟩
  · intro i j k hjk
    by_contra! h
    have H : key (i,k) ≤ key (i,j) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he h
    have hh := Nat.mul_le_mul_right (t+1) (hf i hjk.le)
    change f i k * (t+1) + k.val ≤ f i j * (t+1) + j.val at H
    have h' : j.val < k.val := hjk
    omega
  · intro j k hjk
    exact le_of_not_gt fun h ↦ (not_le_of_gt (by_value (p := e k) (q := e j) h)) (he hjk)

/-- The j-th occurrence of a color must occupy the j-th slot of that color. -/
theorem stable_ext {e g : Merge I t} (he : Stable e) (hg : Stable g)
    (h : colors e = colors g) : e = g := by
  have hf (i : I) (x : Merge I t) :
      Set.range (fun j : Fin t ↦ x.symm (i,j)) = {p | colors x p = i} := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      simp [colors]
    · intro hp
      change (x p).1 = i at hp
      refine ⟨(x p).2,?_⟩
      rw [← hp]
      exact x.symm_apply_apply p
  have hs : e.symm = g.symm := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    have hr : Set.range (fun l : Fin t ↦ e.symm (i,l)) =
        Set.range (fun l : Fin t ↦ g.symm (i,l)) := by
      rw [hf i e,hf i g,h]
    exact congrFun (((he i).range_inj_of_wellFoundedLT (hg i)).mp hr) j
  exact congrArg Equiv.symm hs

#print axioms merge_exists
#print axioms stable_ext
end
end KiwiLean.P6b.Chamber
