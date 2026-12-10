module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Inflating exact descent classes along consecutive blocks of equal size. -/
@[expose] public section
namespace KiwiLean.Wave50_8
open Equiv

/-- A cut at one-based position `j` is the comparison between indices `j-1` and `j`. -/
def HasCuts {n : ℕ} (I : ℕ → Prop) (p : Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → (p j < p i ↔ I j.val)

/-- Every orientation of a path is the descent pattern of a permutation.
Give its j-th vertex the score ±(j+1), then sort by score. -/
theorem exists_hasCuts (n : ℕ) (I : ℕ → Prop) : ∃ p : Perm (Fin n), HasCuts I p := by
  classical
  let score (i : Fin n) : ℤ := if I i.val then -(i.val+1 : ℤ) else i.val+1
  have injective : Function.Injective score := by
    intro i j he
    apply Fin.ext
    simp only [score] at he
    split at he <;> split at he <;> omega
  let s := Tuple.sort score
  have strict : StrictMono (score ∘ s) :=
    (Tuple.monotone_sort score).strictMono_of_injective (injective.comp s.injective)
  refine ⟨s.symm, fun i j h => ?_⟩
  rw [←strict.lt_iff_lt]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, score]
  by_cases hj : I j.val <;> by_cases hi : I i.val <;> simp [hi,hj] <;> omega

def blockPerm {m d : ℕ} (p : Perm (Fin m)) (q : Fin m → Perm (Fin d)) :
    Perm (Fin m × Fin d) where
  toFun x := (p x.1, q x.1 x.2)
  invFun y := (p.symm y.1, (q (p.symm y.1)).symm y.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def inflate {m d : ℕ} (p : Perm (Fin m)) (q : Fin m → Perm (Fin d)) : Perm (Fin (m*d)) :=
  finProdFinEquiv.symm.trans ((blockPerm p q).trans finProdFinEquiv)

@[simp] theorem inflate_apply_block {m d : ℕ} (p : Perm (Fin m)) (q : Fin m → Perm (Fin d))
    (i : Fin m) (a : Fin d) :
    inflate p q (finProdFinEquiv (i,a)) = finProdFinEquiv (p i, q i a) := by
  simp [inflate, blockPerm]

private theorem block_lt {m d : ℕ} (i j : Fin m) (a b : Fin d) :
    finProdFinEquiv (i,a) < finProdFinEquiv (j,b) ↔ i < j ∨ (i = j ∧ a < b) := by
  change a.val + d*i.val < b.val + d*j.val ↔ i < j ∨ (i = j ∧ a < b)
  obtain h|rfl|h := lt_trichotomy i j
  · have := Nat.mul_le_mul_left d (show i.val+1 ≤ j.val from h)
    rw [Nat.mul_succ] at this
    have := a.isLt
    simp [h]; omega
  · simp
  · have := Nat.mul_le_mul_left d (show j.val+1 ≤ i.val from h)
    rw [Nat.mul_succ] at this
    have := b.isLt
    simp [h.asymm,h.ne.symm]; omega

/-- Inflate a smaller permutation having the sampled descent set. Each block may
use any permutation with the prescribed internal descents. -/
theorem inflate_hasCuts {m d : ℕ} (I : ℕ → Prop) (p : Perm (Fin m))
    (q : Fin m → Perm (Fin d)) (hp : HasCuts (fun k => I (d*k)) p)
    (hq : ∀ i, HasCuts (fun k => I (k+d*i.val)) (q i)) : HasCuts I (inflate p q) := by
  intro x y h
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [inflate_apply_block,block_lt]
  change a.val+d*i.val+1=b.val+d*j.val at h
  change _ ↔ I (b.val+d*j.val)
  by_cases he : i = j
  · subst j
    simpa using hq i a b (by omega)
  · have hai := a.isLt
    have hbj := b.isLt
    have ltij : i < j := by
      by_contra! contra
      have := Nat.mul_le_mul_left d (show j.val+1 ≤ i.val from lt_of_le_of_ne contra (Ne.symm he))
      rw [Nat.mul_succ] at this
      omega
    have next : i.val+1 = j.val := by
      by_contra contra
      have gap : i.val+2 ≤ j.val := by have := (show i.val < j.val from ltij); omega
      have := Nat.mul_le_mul_left d gap
      rw [Nat.mul_add, Nat.mul_two] at this
      omega
    have hb : b.val = 0 := by rw [←next, Nat.mul_succ] at h; omega
    simpa [hb,Ne.symm he] using hp i j next

/-- A canonical assignment of inner permutations embeds every sampled descent
class in the desired class on the larger set of positions. -/
theorem exists_block_inflation {m d : ℕ} (I : ℕ → Prop) :
    ∃ q : Fin m → Perm (Fin d), ∀ p : Perm (Fin m),
      HasCuts (fun k => I (d*k)) p → HasCuts I (inflate p q) := by
  choose q hq using fun i : Fin m => exists_hasCuts d (fun k => I (k+d*i.val))
  exact ⟨q, fun p hp => inflate_hasCuts I p q hp hq⟩

#print axioms exists_block_inflation
end KiwiLean.Wave50_8
