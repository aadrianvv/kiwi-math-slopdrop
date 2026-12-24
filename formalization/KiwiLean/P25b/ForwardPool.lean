import KiwiLean.P25b.ForwardTree
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! R408 §6. Uniform finiteness of displayed transfers under suppression.
The possible products are bounded in terms of the number of levels,
the edge alphabet and the hop alphabet. We impose no finiteness
condition on the monoid they generate. -/
noncomputable section
namespace KiwiLean.P25b.Forward
open Finset
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M]

/-- At the least level split off the prefix and suffix, each with
at most a single extra edge. The middle product is empty or a hop. -/
def pool (E H : Finset M) : ℕ → Finset M
  | 0 => {1}
  | d+1 =>
    let P := pool E H d
    let L := insert 1 (image₂ (· * ·) P E)
    let R := insert 1 (image₂ (· * ·) E P)
    P ∪ image₂ (· * ·) (image₂ (· * ·) L (insert 1 H)) R

structure Expanded (p : Path M) (f : ℕ → ℕ) (E H : Finset M) (n : ℕ) : Prop where
  empty : ∀ i, i ≤ n → p.seg i i = 1
  edge : ∀ i, i < n → p.seg i (i+1) ∈ E
  absorbs : ∀ i j, j ≤ n → Absorbs p f i j
  hop : ∀ i j, i < j → j ≤ n → f i = f j →
    (∀ t, i < t → t < j → f i < f t) → p.seg i j ∈ H

namespace Expanded

variable {p : Path M} {f : ℕ → ℕ} {E H : Finset M} {n : ℕ}
    (a : Expanded p f E H n)
include a

/-- Absorption makes the product equal to the first hop, even
if the interval skips over other occurrences of its level. -/
theorem middle {i j : ℕ} (ij : i < j) (jn : j ≤ n) (eq : f i = f j)
    (low : ∀ t, i ≤ t → t ≤ j → f i ≤ f t) : p.seg i j ∈ H := by
  let S := (Ioc i j).filter (fun t => f i = f t)
  have ne : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ij,le_rfl⟩,eq⟩⟩
  let k := S.min' ne
  obtain ⟨hk,ek⟩ := mem_filter.mp (S.min'_mem ne)
  obtain ⟨ik,kj⟩ := mem_Ioc.mp hk
  have hop : p.seg i k ∈ H := by
    refine a.hop i k ik (kj.trans jn) ek ?_
    intro t it tk
    refine lt_of_le_of_ne (low t it.le (tk.le.trans kj)) ?_
    intro et
    exact tk.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨it,tk.le.trans kj⟩,et⟩))
  rcases kj.eq_or_lt with same|lt
  · exact same ▸ hop
  have h : Neighbours f i j (f i) k := ⟨ik.le,kj,ek.symm⟩
  have mul := a.absorbs i j jn (f i) i k k j low ⟨le_rfl,ij.le,rfl⟩ h h
    ⟨ij.le,le_rfl,eq.symm⟩ ik lt
  rwa [← p.add ik.le kj,mul]

theorem products (d b s e : ℕ) (se : s ≤ e) (en : e ≤ n)
    (levels : ∀ t, s ≤ t → t ≤ e → b ≤ f t ∧ f t < b+d) :
    p.seg s e ∈ pool E H d := by
  induction d generalizing b s e with
  | zero =>
    have := levels s le_rfl se
    omega
  | succ d ih =>
    let S := (Icc s e).filter (fun t => f t = b)
    rw [pool]
    by_cases ne : S.Nonempty
    · let i := S.min' ne
      let j := S.max' ne
      obtain ⟨hi,ei⟩ := mem_filter.mp (S.min'_mem ne)
      obtain ⟨hj,ej⟩ := mem_filter.mp (S.max'_mem ne)
      obtain ⟨si,ie⟩ := mem_Icc.mp hi
      obtain ⟨sj,je⟩ := mem_Icc.mp hj
      change s ≤ i at si
      change i ≤ e at ie
      change s ≤ j at sj
      change j ≤ e at je
      have ij : i ≤ j := min'_le _ _ (S.max'_mem ne)
      have left : p.seg s i ∈ insert 1 (image₂ (· * ·) (pool E H d) E) := by
        rcases si.eq_or_lt with eq|lt
        · rw [eq,a.empty i (ie.trans en)]
          exact mem_insert_self ..
        have l : p.seg s (i-1) ∈ pool E H d := by
          refine ih (b+1) _ _ (by omega) (by omega) ?_
          intro t st ti
          have nt : f t ≠ b := fun he => (show t < i by omega).not_ge
            (min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨st,by omega⟩,he⟩))
          have := levels t st (by omega)
          omega
        have r := a.edge (i-1) (by omega)
        rw [show i-1+1=i by omega] at r
        rw [← p.add (show s ≤ i-1 by omega) (by omega : i-1 ≤ i)]
        exact mem_insert_of_mem (mem_image₂_of_mem l r)
      have right : p.seg j e ∈ insert 1 (image₂ (· * ·) E (pool E H d)) := by
        rcases je.eq_or_lt with eq|lt
        · rw [eq,a.empty e en]
          exact mem_insert_self ..
        have r : p.seg (j+1) e ∈ pool E H d := by
          refine ih (b+1) _ _ lt en ?_
          intro t jt te
          have nt : f t ≠ b := fun he => (show j < t by omega).not_ge
            (le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,te⟩,he⟩))
          have := levels t (by omega) te
          omega
        rw [← p.add (Nat.le_succ j) lt]
        exact mem_insert_of_mem (mem_image₂_of_mem (a.edge j (lt.trans_le en)) r)
      have mid : p.seg i j ∈ insert 1 H := by
        rcases ij.eq_or_lt with eq|lt
        · rw [eq,a.empty j (je.trans en)]
          exact mem_insert_self ..
        refine mem_insert_of_mem (a.middle lt (je.trans en) (ei.trans ej.symm) ?_)
        intro t it tj
        exact ei.le.trans (levels t (si.trans it) (tj.trans je)).1
      rw [← p.add sj je,← p.add si ij]
      exact mem_union_right _ (mem_image₂_of_mem (mem_image₂_of_mem left mid) right)
    refine mem_union_left _ (ih (b+1) s e se en ?_)
    intro t st te
    have nt : f t ≠ b := fun he => ne ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨st,te⟩,he⟩⟩
    have := levels t st te
    omega

#print axioms products
end Expanded
end KiwiLean.P25b.Forward
