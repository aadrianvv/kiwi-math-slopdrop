import KiwiLean.P25b.ForwardTests
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Sigma

/-! R408 §6, initial split. Present a finite labelled tree by the edge
lists of its branches in root-to-leaf order. The level is a function
of the list to a node, independent of the leaf used to access it. -/
noncomputable section
namespace KiwiLean.P25b.Forward
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [Monoid A]

def chain (xs : List A) : Path A where
  seg i j := ((xs.take j).drop i).prod
  add := by
    intro i j k ij jk
    have eq := List.prod_take_mul_prod_drop ((xs.take k).drop i) (j-i)
    rw [List.take_drop, List.drop_drop, Nat.add_sub_of_le ij,
      List.take_take, inf_eq_left.mpr jk] at eq
    exact eq

theorem chain_prefix (xs : List A) (t : ℕ) : Agree (chain (xs.take t)) (chain xs) t := by
  intro i j _ jt
  simp only [chain,List.take_take,inf_eq_left.mpr jt]

variable {ι : Type*}

structure TreeSplit (branch : ι → List A) where
  bound : ℕ
  level : List A → ℕ
  bounded : ∀ xs, level xs < bound
  sound : ∀ a s e, e ≤ (branch a).length →
    Absorbs (chain (branch a)) (fun t => level ((branch a).take t)) s e

def onBranches {S : Set A} (F : Restricted S) (branch : ι → List A)
    (mem : ∀ a i j, i < j → j ≤ (branch a).length → (chain (branch a)).seg i j ∈ S) :
    TreeSplit branch where
  bound := F.bound
  level xs := F.level (chain xs) xs.length
  bounded xs := F.bounded _ _
  sound := by
    intro a s e es h i j u v minimum atI atJ atU atV ij uv
    have eq (t) (te : t ≤ e) :
        F.level (chain ((branch a).take t)) ((branch a).take t).length =
          F.level (chain (branch a)) t := by
      rw [List.length_take,inf_eq_left.mpr (te.trans es)]
      exact F.online (chain_prefix _ _)
    have move {t} (w : Neighbours (fun t =>
        F.level (chain ((branch a).take t)) ((branch a).take t).length) s e h t) :
        Neighbours (F.level (chain (branch a))) s e h t :=
      ⟨w.1,w.2.1,(eq t w.2.1).symm.trans w.2.2⟩
    exact F.sound _ s e (fun i j _ lt le => mem a i j lt (le.trans es))
      h i j u v (fun t l r => (minimum t l r).trans_eq (eq t r))
      (move atI) (move atJ) (move atU) (move atV) ij uv

variable {M : ℕ → Type*} [∀ n, Monoid (M n)] [∀ n, Finite (M n)]

/-- The height may depend on the input tree. Absorption, including
idempotence, holds simultaneously at every arity. -/
def initial [Finite ι] (branch : ι → List (∀ n, M n)) : TreeSplit branch := by
  let I (a : ι) := Fin ((branch a).length+1)
  let sample (z : Σ a, I a × I a) := (chain (branch z.1)).seg z.2.1 z.2.2
  letI := Fintype.ofFinite ι
  refine onBranches (tested sample) branch ?_
  intro a i j ij jl
  exact ⟨⟨a,⟨i,by omega⟩,⟨j,by omega⟩⟩,rfl⟩

#print axioms initial
end KiwiLean.P25b.Forward
