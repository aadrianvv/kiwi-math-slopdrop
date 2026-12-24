import KiwiLean.R412.ClockParameters

/-!
# R412: actual carrier lists and the ancestor identity

There is one carrier per color and cell label, not per vertex. Empty
cells are harmless. Each nonempty cell has one representative shared
by all descendants. The finite prefix built from a top cell truncates
to exactly the prefix built at the corresponding ancestor.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Shifts

abbrev Cell (X : Type*) (M : ℕ) := Fin M × X

structure Tower (X : Type*) (M : ℕ) where
  fallback : X
  color : ℕ → Fin M → X → X
  padded : ℕ → X → Fin M

namespace Tower

variable {X : Type*} [Fintype X] {M : ℕ} (T : Tower X M)

def cells (h : ℕ) (t : Cell X M) : Finset X :=
  univ.filter fun x => T.color h t.1 x = t.2

def select (h : ℕ) (x : X) : Cell X M := (T.padded h x, T.color h (T.padded h x) x)

theorem mem_select (h : ℕ) (x : X) : x ∈ T.cells h (T.select h x) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

/-- Use a self-representing label whenever possible. On arbitrary
nonempty cells with external labels the fallback choice is as before. -/
def representative (z y : X) (U : Finset X) : X :=
  if y ∈ U then y else if hc : U.Nonempty then hc.choose else z

def seed (h : ℕ) (t : Cell X M) :=
  representative T.fallback t.2 (T.cells h t)

theorem seed_mem {h : ℕ} {t : Cell X M} (hc : (T.cells h t).Nonempty) :
    T.seed h t ∈ T.cells h t := by
  by_cases ht : t.2 ∈ T.cells h t
  · rw [seed,representative,ite_eq_left ht]
    exact ht
  rw [seed,representative,ite_eq_right ht,dite_eq_left hc]
  exact hc.choose_spec

def climb (j : ℕ) (t : Cell X M) : ℕ → Cell X M
  | 0 => t
  | k+1 => T.select (j-(k+1)) (T.seed (j-k) (climb j t k))

def ancestor (j : ℕ) (t : Cell X M) (h : ℕ) := T.climb j t (j-h)

@[simp] theorem ancestor_top (j : ℕ) (t : Cell X M) : T.ancestor j t j = t := by
  simp [ancestor,climb]

theorem ancestor_step {j h : ℕ} (t : Cell X M) (hh : h < j) :
    T.ancestor j t h = T.select h (T.seed (h+1) (T.ancestor j t (h+1))) := by
  unfold ancestor
  rw [show j-h = j-(h+1)+1 by omega,climb, show j-(j-(h+1)+1) = h by omega,
    show j-(j-(h+1)) = h+1 by omega]

theorem ancestor_comp {j h i : ℕ} (t : Cell X M) (hh : h ≤ j) (hi : i ≤ h) :
    T.ancestor h (T.ancestor j t h) i = T.ancestor j t i := by
  induction hi using Nat.decreasingInduction with
  | self => exact T.ancestor_top _ _
  | of_succ i hi ih =>
    rw [T.ancestor_step _ hi,T.ancestor_step t (hi.trans_le hh),ih]

def centres (j : ℕ) (t : Cell X M) (y : X) (h : ℕ) : X :=
  if h < j then T.seed (h+1) (T.ancestor j t (h+1)) else y

@[simp] theorem centres_top (j : ℕ) (t : Cell X M) (y : X) : T.centres j t y j = y :=
  ite_eq_right (by omega)

theorem centres_prefix {j h : ℕ} (t : Cell X M) (y z : X) (hh : h ≤ j) :
    ∀ i < h, T.centres h (T.ancestor j t h) z i = T.centres j t y i := by
  intro i hi
  rw [centres,ite_eq_left hi,centres,ite_eq_left (hi.trans_le hh),T.ancestor_comp t hh hi]

/-- At level zero all colors are constant. The remaining levels
use the actual sparse partitions of the preceding metric. -/
def valid (D : ℕ → PseudoMetricSpace X) (u : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ p x y, T.color 0 p x = T.color 0 p y) ∧
  ∀ i < N, Partitions (D i) (u i) M (T.color (i+1)) ∧
    ∀ x w, pdist (D i) x w ≤ u i/(8*M) →
      T.color (i+1) (T.padded (i+1) x) w = T.color (i+1) (T.padded (i+1) x) x

theorem exists_valid (z : X) (D : ℕ → PseudoMetricSpace X) (u : ℕ → ℝ)
    (hu : ∀ i, 0 < u i) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ T : Tower X (4096*k), T.valid D u N := by
  choose c hc using fun i => exists_partitions (D i) (hu i) hk hn
  choose p hp using fun i => (hc i).2.1
  let T : Tower X (4096*k) := ⟨z,fun h => if h = 0 then fun _ _ => z else c (h-1),
    fun h => p (h-1)⟩
  refine ⟨T,fun _ _ _ => rfl,fun i _ => ?_⟩
  simpa only [T,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using And.intro (hc i) (hp i)

end Tower

end KiwiLean.R412.Bump
