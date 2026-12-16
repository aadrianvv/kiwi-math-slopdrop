import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Finite-prefix fusion for the Galvin open Ramsey argument

A stage has a finite installed prefix and an infinite remaining tail.
The next stage installs one new point of that tail and keeps an
infinite tail beyond it. The limit is the range of the installed
points. In particular, all limit points after the n-th installed
point already lie in the next stage's tail.
-/

set_option autoImplicit false

namespace KiwiLean.R190.TailFusion

open Set

/-- Finite prefix, infinite reservoir, and a problem-specific invariant. -/
structure Stage (ambient : Set ℕ) (P : Finset ℕ → Set ℕ → Prop) where
  installed : Finset ℕ
  tail : Set ℕ
  prefixInside : (installed : Set ℕ) ⊆ ambient
  tailInside : tail ⊆ ambient
  infinite : tail.Infinite
  separated : ∀ a ∈ installed, ∀ b ∈ tail, a < b
  good : P installed tail

/-- A single fusion step installs an actual reservoir point and
then retains only reservoir points larger than it. -/
structure Successor {ambient : Set ℕ} {P : Finset ℕ → Set ℕ → Prop} (old : Stage ambient P) where
  stage : Stage ambient P
  point : ℕ
  oldTail : point ∈ old.tail
  prefix_eq : stage.installed = insert point old.installed
  tail_subset : stage.tail ⊆ old.tail ∩ Ioi point

structure Run (ambient : Set ℕ) (P : Finset ℕ → Set ℕ → Prop) where
  start : Stage ambient P
  empty_start : start.installed = ∅
  advance : ∀ s : Stage ambient P, Successor s

namespace Run

variable {ambient : Set ℕ} {P : Finset ℕ → Set ℕ → Prop} (run : Run ambient P)

def stage : ℕ → Stage ambient P
  | 0 => run.start
  | n + 1 => (run.advance (stage n)).stage

def point (n : ℕ) : ℕ := (run.advance (run.stage n)).point

def result : Set ℕ := Set.range run.point

@[simp] theorem point_mem_tail (n : ℕ) : run.point n ∈ (run.stage n).tail :=
  (run.advance (run.stage n)).oldTail

theorem prefix_succ (n : ℕ) : (run.stage (n + 1)).installed = insert (run.point n) (run.stage n).installed :=
  (run.advance (run.stage n)).prefix_eq

theorem tail_succ (n : ℕ) : (run.stage (n + 1)).tail ⊆ (run.stage n).tail ∩ Ioi (run.point n) :=
  (run.advance (run.stage n)).tail_subset

theorem prefix_eq_image (n : ℕ) : (run.stage n).installed = (Finset.range n).image run.point := by
  induction n with
  | zero => simpa only [stage, Finset.range_zero, Finset.image_empty] using run.empty_start
  | succ n ih => rw [prefix_succ, ih, Finset.range_add_one, Finset.image_insert]

theorem prefix_monotone : Monotone (fun n => (run.stage n).installed) :=
  monotone_nat_of_le_succ fun n => by rw [prefix_succ]; exact Finset.subset_insert _ _

theorem tail_antitone : Antitone (fun n => (run.stage n).tail) :=
  antitone_nat_of_succ_le fun n => fun _ h => (run.tail_succ n h).1

theorem point_strictMono : StrictMono run.point := by
  intro i j lt
  have inside : run.point i ∈ (run.stage j).installed := by
    rw [prefix_eq_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr lt)
  exact (run.stage j).separated _ inside _ (run.point_mem_tail j)

theorem result_infinite : run.result.Infinite :=
  Set.infinite_range_of_injective run.point_strictMono.injective

theorem result_subset_ambient : run.result ⊆ ambient := by
  rintro _ ⟨n, rfl⟩
  exact (run.stage n).tailInside (run.point_mem_tail n)

theorem result_subset_initial_tail : run.result ⊆ run.start.tail := by
  rintro _ ⟨n, rfl⟩
  exact run.tail_antitone (Nat.zero_le n) (run.point_mem_tail n)

theorem result_above_point_subset_tail (n : ℕ) :
    run.result ∩ Ioi (run.point n) ⊆ (run.stage (n + 1)).tail := by
  rintro _ ⟨⟨m, rfl⟩, high⟩
  exact run.tail_antitone (Nat.succ_le_of_lt (run.point_strictMono.lt_iff_lt.mp high))
    (run.point_mem_tail m)

/-- A finite subset of the limit bounded by the n-th selected point
is in the prefix immediately after that point is selected. -/
theorem bounded_subset_prefix (n : ℕ) {s : Finset ℕ} (inResult : (s : Set ℕ) ⊆ run.result)
    (bounded : ∀ a ∈ s, a ≤ run.point n) : s ⊆ (run.stage (n + 1)).installed := by
  intro a aIn
  obtain ⟨m, rfl⟩ := inResult aIn
  rw [prefix_eq_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (run.point_strictMono.le_iff_le.mp (bounded _ aIn))))

/-- Every finite subset of the limit is installed at a finite stage. -/
theorem finite_subset_some_prefix {s : Finset ℕ} (inResult : (s : Set ℕ) ⊆ run.result) :
    ∃ n, s ⊆ (run.stage n).installed := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert a s absent ih =>
    obtain ⟨i, same⟩ := inResult (Finset.mem_insert_self a s)
    obtain ⟨j, inPrefix⟩ := ih (fun _ h => inResult (Finset.mem_insert_of_mem h))
    have aInstalled : a ∈ (run.stage (i + 1)).installed := by
      rw [← same, prefix_succ]
      exact Finset.mem_insert_self _ _
    refine ⟨max (i + 1) j, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact run.prefix_monotone (le_max_left _ _) aInstalled
    · exact inPrefix.trans (run.prefix_monotone (le_max_right _ _))

end Run
end KiwiLean.R190.TailFusion
