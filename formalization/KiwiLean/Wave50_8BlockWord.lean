module

public import KiwiLean.Wave50_8Decode
public import KiwiLean.Wave50_8Inflation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# Block labels of the inflated inverse permutation word

The inverse word lists the positions in order of increasing value. Projecting
its positions to their block numbers repeats the smaller inverse word
consecutively, `d` times per entry.
-/

@[expose] public section

namespace KiwiLean.Wave50_8

open Equiv

/-- The positions in order of increasing value. -/
def inverseWord {n : ℕ} (p : Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (p.symm i).val

theorem inverseWord_nodup {n : ℕ} (p : Perm (Fin n)) : (inverseWord p).Nodup :=
  List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.symm.injective)

theorem inverseWord_injective {n : ℕ} :
    Function.Injective (inverseWord (n := n)) := by
  intro p q h
  have hs : p.symm = q.symm := Equiv.ext fun i =>
    Fin.ext (congrFun (List.ofFn_injective h) i)
  simpa using congrArg Equiv.symm hs

@[simp] theorem inflate_symm_apply_block {m d : ℕ}
    (p : Perm (Fin m)) (q : Fin m → Perm (Fin d)) (i : Fin m) (a : Fin d) :
    (inflate p q).symm (finProdFinEquiv (i, a)) =
      finProdFinEquiv (p.symm i, (q (p.symm i)).symm a) := by
  apply (inflate p q).injective
  rw [Equiv.apply_symm_apply, inflate_apply_block]
  simp

private theorem blockLabel_inflate_symm_apply_block {m d : ℕ}
    (p : Perm (Fin m)) (q : Fin m → Perm (Fin d)) (i : Fin m) (a : Fin d) :
    ((inflate p q).symm (finProdFinEquiv (i, a))).val / d = (p.symm i).val := by
  rw [inflate_symm_apply_block]
  change (((q (p.symm i)).symm a).val + d * (p.symm i).val) / d = (p.symm i).val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a.isLt),
    Nat.div_eq_of_lt ((q (p.symm i)).symm a).isLt, Nat.zero_add]

private theorem ofFn_finProdFinEquiv {m d : ℕ} {α : Type*} (f : Fin (m * d) → α) :
    List.ofFn f = (List.ofFn fun i : Fin m =>
      List.ofFn fun a : Fin d => f (finProdFinEquiv (i, a))).flatten := by
  conv_lhs => rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext a
  congr 1
  apply Fin.ext
  change i.val * d + a.val = a.val + d * i.val
  ac_rfl

/-- Project the inflated inverse word to block labels by integer division. -/
theorem map_inverseWord_inflate {m d : ℕ}
    (p : Perm (Fin m)) (q : Fin m → Perm (Fin d)) :
    (inverseWord (inflate p q)).map (· / d) =
      Wave50_8Decode.blockWord d (inverseWord p) := by
  rw [inverseWord, List.map_ofFn, ofFn_finProdFinEquiv]
  unfold Wave50_8Decode.blockWord inverseWord
  rw [List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def, blockLabel_inflate_symm_apply_block, List.ofFn_const]

/-- A rightward slide of a position in the inflated inverse word is decoded
from the first occurrences of the projected labels. -/
theorem rightSlide_inverseWord_inflate {m d : ℕ}
    {p : Perm (Fin m)} {q : Fin m → Perm (Fin d)}
    {before middle after : List ℕ} {x : ℕ} (hd : 2 ≤ d)
    (h : inverseWord (inflate p q) = before ++ (x :: (middle ++ after))) :
    Wave50_8Decode.firstOrder (((before ++ middle) ++ (x :: after)).map (· / d)) =
      inverseWord p := by
  simp only [List.map_append, List.map_cons]
  apply Wave50_8Decode.rightSlide_firstOrder hd (inverseWord_nodup p)
  simpa only [map_inverseWord_inflate, List.map_append, List.map_cons]
    using congrArg (List.map (· / d)) h

/-- A leftward slide of a position in the inflated inverse word is decoded
from the last occurrences of the projected labels. -/
theorem leftSlide_inverseWord_inflate {m d : ℕ}
    {p : Perm (Fin m)} {q : Fin m → Perm (Fin d)}
    {before middle after : List ℕ} {x : ℕ} (hd : 2 ≤ d)
    (h : inverseWord (inflate p q) = (before ++ middle) ++ (x :: after)) :
    Wave50_8Decode.lastOrder ((before ++ (x :: (middle ++ after))).map (· / d)) =
      inverseWord p := by
  simp only [List.map_append, List.map_cons]
  apply Wave50_8Decode.leftSlide_lastOrder hd (inverseWord_nodup p)
  simpa only [map_inverseWord_inflate, List.map_append, List.map_cons]
    using congrArg (List.map (· / d)) h

#print axioms inverseWord_injective
#print axioms map_inverseWord_inflate
#print axioms rightSlide_inverseWord_inflate
#print axioms leftSlide_inverseWord_inflate

end KiwiLean.Wave50_8
