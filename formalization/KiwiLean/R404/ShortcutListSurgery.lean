import KiwiLean.R404.ShortcutPackingCount
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! R404 SHORTCUTS §3: literal list surgery and loop erasure.
An increasing index map transports every wide interval of an
ordered subsequence. In particular it applies to the actual
loop-erasing graph walk `bypass`, preserving endpoints. -/

noncomputable section

open Set Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404

def shortcutListPoint {X : Type*} [Inhabited X] (p : List X) (k : ℕ) : X :=
  (p[k]?).getD default

def shortcutListPackingCount {X : Type*} [PseudoMetricSpace X] [Inhabited X] (p : List X) (a : ℝ) : ℕ :=
  shortcutPackingCount (shortcutListPoint p) p.length a

theorem ordered_index_map_of_sublist {X : Type*} [Inhabited X] {old new : List X}
    (h : new <+ old) :
    ∃ f : ℕ → ℕ, (∀ i < new.length, f i < old.length) ∧
      (∀ i j, i < j → j < new.length → f i < f j) ∧
      (∀ i < new.length, shortcutListPoint new i = shortcutListPoint old (f i)) := by
  induction h with
  | slnil =>
    exact ⟨id,(by simp),(by simp),(by simp)⟩
  | cons x h ih =>
    obtain ⟨f,h₁,h₂,h₃⟩ := ih
    refine ⟨fun i => f i+1,?_,?_,?_⟩
    · intro i hi
      simpa only [List.length_cons,Nat.add_lt_add_iff_right] using h₁ i hi
    · intro i j hij hj
      exact Nat.add_lt_add_right (h₂ i j hij hj) _
    · intro i hi
      simpa only [shortcutListPoint,List.getElem?_cons_succ] using h₃ i hi
  | cons_cons x h ih =>
    obtain ⟨f,h₁,h₂,h₃⟩ := ih
    let g : ℕ → ℕ
      | 0 => 0
      | i+1 => f i+1
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simp [g]
      | succ i => exact Nat.succ_lt_succ (h₁ i (Nat.lt_of_succ_lt_succ hi))
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => simp [g]
        | succ i =>
          exact Nat.succ_lt_succ (h₂ i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj))
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => simpa only [g,shortcutListPoint,List.getElem?_cons_succ] using h₃ i (Nat.lt_of_succ_lt_succ hi)

theorem shortcutListPackingCount_le_of_sublist {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    {old new : List X} {a : ℝ} (h : new <+ old) :
    shortcutListPackingCount new a ≤ shortcutListPackingCount old a := by
  obtain ⟨f,h₁,h₂,h₃⟩ := ordered_index_map_of_sublist h
  exact shortcutPackingCount_mono_of_ordered_subsequence f h₁ h₂ h₃

theorem shortcutListPoint_append_left {X : Type*} [Inhabited X]
    (front back : List X) {i : ℕ} (hi : i < front.length) :
    shortcutListPoint (front++back) i = shortcutListPoint front i := by
  unfold shortcutListPoint
  rw [List.getElem?_append_left hi]

theorem shortcutListPoint_append_right {X : Type*} [Inhabited X]
    (front back : List X) (i : ℕ) :
    shortcutListPoint (front++back) (front.length+i) = shortcutListPoint back i := by
  unfold shortcutListPoint
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [show front.length+i-front.length = i by omega]

/-- A shortcut gives a strict decrease even after erasing loops
from the concatenated walk, provided the erased path is an ordered
subsequence, as is true of actual graph bypass. -/
theorem shortcutListPackingCount_strict_after_erasure {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    (front mid replacement back erased : List X) {a : ℝ} (ha : 0 < a)
    (hErase : erased <+ (front++(replacement++back)))
    (hShort : ∀ i j, i < replacement.length → j < replacement.length →
      dist (shortcutListPoint replacement i) (shortcutListPoint replacement j) < a)
    {i j : ℕ} (hij : i ≤ j) (hj : j < mid.length)
    (hStep : ∀ k, i ≤ k → k < j → dist (shortcutListPoint mid k) (shortcutListPoint mid (k+1)) ≤ a)
    (hFar : 12*a ≤ dist (shortcutListPoint mid i) (shortcutListPoint mid j)) :
    shortcutListPackingCount erased a < shortcutListPackingCount (front++(mid++back)) a := by
  let old := shortcutListPoint (front++(mid++back))
  let new := shortcutListPoint (front++(replacement++back))
  let L := front.length
  let M := mid.length
  let S := replacement.length
  let R := back.length
  have hL (k : ℕ) (hk : k < L) : new k = old k := by
    exact (shortcutListPoint_append_left front _ hk).trans (shortcutListPoint_append_left front _ hk).symm
  have hR (k : ℕ) : new (L+S+k) = old (L+M+k) := by
    dsimp only [new,old,L,S,M]
    rw [add_assoc,add_assoc,shortcutListPoint_append_right,shortcutListPoint_append_right,
      shortcutListPoint_append_right,shortcutListPoint_append_right]
  have hOld (k : ℕ) (hk : k < M) : old (L+k) = shortcutListPoint mid k :=
    (shortcutListPoint_append_right front _ k).trans (shortcutListPoint_append_left mid back hk)
  have hNew (k : ℕ) (hk : k < S) : new (L+k) = shortcutListPoint replacement k :=
    (shortcutListPoint_append_right front _ k).trans (shortcutListPoint_append_left replacement back hk)
  have hS (k l : ℕ) (hk : L ≤ k) (hk' : k < L+S) (hl : L ≤ l) (hl' : l < L+S) :
      dist (new k) (new l) < a := by
    have H := hShort (k-L) (l-L) (by omega) (by omega)
    rw [← hNew _ (by omega),← hNew _ (by omega),Nat.add_sub_of_le hk,Nat.add_sub_of_le hl] at H
    exact H
  have hA (k : ℕ) (hk : L+i ≤ k) (hk' : k < L+j) :
      dist (old k) (old (k+1)) ≤ a := by
    have H := hStep (k-L) (by omega) (by omega)
    rw [← hOld _ (by omega),← hOld _ (by omega),Nat.add_sub_of_le (show L ≤ k by omega),← add_assoc,
      Nat.add_sub_of_le (show L ≤ k by omega)] at H
    exact H
  have hD : 12*a ≤ dist (old (L+i)) (old (L+j)) := by
    rw [hOld _ (hij.trans_lt hj),hOld _ hj]
    exact hFar
  have hh := shortcutPackingCount_strict_of_diameter_shortcut old new (R := R)
    ha hL (fun k _ => hR k) hS (i := L+i) (j := L+j) (by omega) (by omega) (by omega) hA hD
  have hh' : shortcutListPackingCount (front++(replacement++back)) a <
      shortcutListPackingCount (front++(mid++back)) a := by
    simpa only [shortcutListPackingCount,List.length_append,← add_assoc,L,S,M,R,new,old] using hh
  exact (shortcutListPackingCount_le_of_sublist hErase).trans_lt hh'

theorem shortcutListPackingCount_walkBypass_lt_of_shortcut {V X : Type*} [PseudoMetricSpace X] [Inhabited X]
    [DecidableEq V] {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (embed : V → X)
    (front mid replacement back : List X) {a : ℝ} (ha : 0 < a)
    (hRaw : p.support.map embed = front++(replacement++back))
    (hShort : ∀ i j, i < replacement.length → j < replacement.length →
      dist (shortcutListPoint replacement i) (shortcutListPoint replacement j) < a)
    {i j : ℕ} (hij : i ≤ j) (hj : j < mid.length)
    (hStep : ∀ k, i ≤ k → k < j → dist (shortcutListPoint mid k) (shortcutListPoint mid (k+1)) ≤ a)
    (hFar : 12*a ≤ dist (shortcutListPoint mid i) (shortcutListPoint mid j)) :
    shortcutListPackingCount (p.bypass.support.map embed) a < shortcutListPackingCount (front++(mid++back)) a := by
  have hSub : p.bypass.support.map embed <+ p.support.map embed := p.support_bypass_sublist_support.map embed
  rw [hRaw] at hSub
  exact shortcutListPackingCount_strict_after_erasure front mid replacement back _ ha hSub hShort hij hj hStep hFar

#print axioms shortcutListPackingCount_strict_after_erasure
#print axioms shortcutListPackingCount_walkBypass_lt_of_shortcut

end KiwiLean.R404
