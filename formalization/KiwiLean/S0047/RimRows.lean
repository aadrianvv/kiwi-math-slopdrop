import KiwiLean.S0047.PartitionCodes
import Mathlib.Order.Interval.Finset.Nat

/-! A purely integer, finite-row Murnaghan--Nakayama recurrence. The bounded tests do not
enumerate a permutation group, and all their inputs are ordinary lists of natural numbers. -/
namespace KiwiLean.S0047
open Finset

def readRow (rows : List ℕ) (i : ℕ) : ℕ := rows[i]?.getD 0

@[simp] theorem readRow_rowLens (μ : YoungDiagram) (i : ℕ) :
    readRow μ.rowLens i = μ.rowLen i := by
  by_cases hi : i < μ.rowLens.length
  · simp [readRow, List.getElem?_eq_getElem hi]
  · have hnot : ¬ (i,0) ∈ μ := by
      simpa only [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.length_rowLens] using hi
    have hz : μ.rowLen i = 0 := by
      rw [YoungDiagram.mem_iff_lt_rowLen] at hnot
      omega
    simp [readRow, List.getElem?_eq_none (Nat.le_of_not_gt hi), hz]

def changedRows (u v : List ℕ) : Finset ℕ :=
  (range (max u.length v.length)).filter fun i => readRow v i < readRow u i

def rowRimTest (u v : List ℕ) : Bool :=
  let m := max u.length v.length
  let h := changedRows u v
  decide ((∀ i ∈ range m, readRow v i ≤ readRow u i) ∧
    (∃ a ∈ h, ∃ b ∈ h, h=Icc a b) ∧
    (∀ i ∈ h, i+1 ∈ h → readRow u (i+1) = readRow v i + 1))

def rowRimWeight (u v : List ℕ) : ℤ :=
  if rowRimTest u v then (-1)^((changedRows u v).card-1) else 0

def mnRows (rows : List ℕ) : List ℕ → ℤ
  | [] => if rows=[] then 1 else 0
  | _::xs => ((partitionRows xs.sum xs.sum).map fun v =>
      rowRimWeight rows v * mnRows v xs).sum

theorem partitionRows_nodup : ∀ n k, (partitionRows n k).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero => simp [partitionRows]
    | succ n =>
      induction k with
      | zero => simp [partitionRows]
      | succ k hrec =>
        rw [partitionRows]
        split_ifs with hk
        · apply hrec.append (List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) (ih (n-k) (by omega) (k+1)))
          intro w hw hright
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hright
          have hbounded := ((mem_partitionRows _ _ _).mp hw).2.2 _ List.mem_cons_self
          omega
        · simpa

/-- A supplied integer table can be validated one bounded layer at a time, independently of
the code which produced its candidate entries. -/
def mnLayerOK (F : List ℕ → List ℕ → ℤ) (n : ℕ) : Bool :=
  (partitionRows n n).all fun u => (partitionRows n n).all fun c =>
    match c with
    | [] => F u [] == (if u=[] then 1 else 0)
    | a::xs => F u (a::xs) == ((partitionRows xs.sum xs.sum).map fun v =>
        rowRimWeight u v * F v xs).sum

theorem certified_mnRows {N : ℕ} (F : List ℕ → List ℕ → ℤ) (hF : ∀ n ≤ N, mnLayerOK F n) :
    ∀ c u : List ℕ, c.sum ≤ N → c ∈ partitionRows c.sum c.sum →
      u ∈ partitionRows c.sum c.sum → F u c = mnRows u c := by
  intro c
  induction c with
  | nil =>
    intro u hn hc hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp (hF _ hn) _ hu) _ hc
    simpa [mnRows] using h
  | cons a xs ih =>
    intro u hn hc hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp (hF _ hn) _ hu) _ hc
    change (F u (a::xs) == _) = true at h
    rw [beq_iff_eq] at h
    rw [h, mnRows]
    have hxs : xs ∈ partitionRows xs.sum xs.sum := by
      rw [mem_partitionRows]
      have hvalid := (mem_partitionRows _ _ _).mp hc
      exact ⟨rfl, (List.sortedGE_cons.mp hvalid.2.1).2,
        fun x hx => ⟨(hvalid.2.2 x (List.mem_cons_of_mem _ hx)).1, List.le_sum_of_mem hx⟩⟩
    congr 1
    apply List.map_congr_left
    intro v hv
    rw [ih _ (by rw [List.sum_cons] at hn; omega) hxs hv]

#print axioms certified_mnRows
#print axioms partitionRows_nodup
end KiwiLean.S0047
