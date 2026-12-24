module

public import KiwiLean.P5a.ClockDensity
public import KiwiLean.P5a.ClockCutCounts

/-! # The canonical cuts of a clock-density tree

The time interval assigned to a spatial block starts at the first visit
to or beyond its left edge and ends at the analogous right-edge time.
This convention also locates empty intervals, so sibling boundaries agree. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset

abbrev CutTree := (m : ℕ) → ClockNode m → Finset ℕ
abbrev TargetNoise := (m : ℕ) → ClockNode m → ℕ → ℝ

/-- First time at or above an edge, capped by the horizon. -/
def edgeTime (z : ℕ → ℤ) (n : ℕ) (x : ℤ) : ℕ :=
  (insert n ((range n).filter (fun t => x ≤ z t))).min' ⟨n, mem_insert_self _ _⟩

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {d n m t : ℕ} {r x : ℤ} {c : ℝ}

theorem edgeTime_le (z : ℕ → ℤ) (n : ℕ) (x : ℤ) : edgeTime z n x ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

theorem edgeTime_le_iff (hz : Monotone z) (ht : t < n) :
    edgeTime z n x ≤ t ↔ x ≤ z t := by
  constructor
  · intro he
    have h : edgeTime z n x ∈ insert n ((range n).filter (fun i => x ≤ z i)) := min'_mem _ _
    have h₁ := (mem_insert.mp h).resolve_left (he.trans_lt ht).ne
    exact (mem_filter.mp h₁).2.trans (hz he)
  · exact fun h => min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ht, h⟩))

theorem edgeTime_mono (z : ℕ → ℤ) (n : ℕ) : Monotone (edgeTime z n) := by
  intro x y h
  have hy : edgeTime z n y ∈ insert n ((range n).filter (fun i => y ≤ z i)) := min'_mem _ _
  rcases mem_insert.mp hy with he | he
  · rw [he]
    exact edgeTime_le _ _ _
  · obtain ⟨ht,hy'⟩ := mem_filter.mp he
    exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ht,h.trans hy'⟩))

theorem times_edges (hz : Monotone z) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) :
    times z n (block r d p) = Ico (edgeTime z n (left r d p))
      (edgeTime z n (left r d p + width d m)) := by
  ext t
  rw [mem_times, block, mem_Ico, mem_Ico]
  by_cases ht : t < n
  · rw [edgeTime_le_iff hz ht, ← not_le (b := t) (a := edgeTime _ _ _),
      edgeTime_le_iff hz ht, not_le]
    simp [ht]
  · exact iff_of_false (fun h => ht h.1) (fun h => ht (h.2.trans_le (edgeTime_le _ _ _)))

/-- The clock used for the mark scan at a nonroot node. -/
noncomputable def parentClock (K : ℝ → ℝ) (S : ℕ → ℝ) (r : ℤ) (d : ℕ)
    (q : ClockNode (m + 1)) (t : ℕ) : ℝ :=
  blockClock K (block r d (clockParent q)) (S t)

/-- At base precision the mass spacing is c times the child width.
The root is not scanned. -/
noncomputable def canonicalCuts (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) : CutTree
  | 0, _ => ∅
  | m + 1, q =>
    ClockCut.cut (parentClock K S r d q) (c * width d (m + 1))
      (edgeTime z n (left r d q)) (edgeTime z n (left r d q + width d (m + 1)))

/-- The two properties of the cuts needed for the correction formula.
Only the child intervals enter the local error bound. -/
structure CutControl (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (J : CutTree) (E : ℝ) : Prop where
  interval : ∀ m < d, ∀ q, ∃ i j, J (m+1) q = Ico i j
  inside : ∀ m < d, ∀ q, J (m+1) q ⊆ times z n (block r d q)
  loss : ∀ m < d, ∀ q,
    (∑ t ∈ times z n (block r d q) \ J (m+1) q, parentClock K S r d q t) ≤
      E * width d (m+1)

theorem parentClock_valid (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (S : ℕ → ℝ) (r : ℤ) (d : ℕ) (q : ClockNode (m+1)) :
    ClockCut.Valid (parentClock K S r d q) (c * width d (m + 1)) := by
  have hw : 1 ≤ (width d (m+1) : ℝ) := by exact_mod_cast width_pos d (m+1)
  refine ⟨by positivity, fun t => blockClock_nonneg hK _ _, ?_⟩
  intro t
  unfold parentClock blockClock
  apply expect_le (block_nonempty _ _ _)
  intro a _
  unfold cellClock
  linarith only [hC (S t - a), hC (S t - (a+1 : ℤ)), le_mul_of_one_le_right hc.le hw]

theorem canonicalCuts_control (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (hz : Monotone z) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (d : ℕ) :
    CutControl K S z n r d (canonicalCuts K S z n r d c) (4*c) := by
  constructor
  · intro m _ q
    rw [canonicalCuts, ClockCut.cut]
    exact ⟨_,_,rfl⟩
  · intro m _ q
    rw [canonicalCuts, times_edges hz]
    exact ClockCut.cut_subset _ _ _ _
  · intro m _ q
    rw [canonicalCuts, times_edges hz, mul_assoc]
    exact (parentClock_valid hK hc hC S r d q).lost_mass _ _

end KiwiLean.P5a.ClockGrid
