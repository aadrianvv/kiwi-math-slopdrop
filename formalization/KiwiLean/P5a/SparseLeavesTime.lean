module

public import KiwiLean.P5a.SparseLeaves
public import KiwiLean.P5a.ClockCorrectionCuts
public import KiwiLean.P5a.SparseScan

/-! Sparse labels in traversal order give a variable-spacing scan. Even
when a block has no visits, the two neighboring time intervals abut. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid

open ClockGrid Finset
variable {m d i j n : ℕ} {r : ℤ} {S : Finset (ClockNode m)} {z : ℕ → ℤ}

noncomputable def label (S : Finset (ClockNode m)) (r : ℤ) (d i : ℕ) : Leaf :=
  if h : i < (enumerate S r d).length then (enumerate S r d)[i] else ⟨0, fun _ => false⟩

theorem label_eq (hi' : i < (enumerate S r d).length) :
    label S r d i = (enumerate S r d)[i] := by rw [label, dite_eq_left hi']

theorem label_mem (hi' : i < (enumerate S r d).length) :
    (label S r d i).2 ∈ leaves S (label S r d i).1 := by
  rw [label_eq hi']
  exact mem_enumerate.mp (List.getElem_mem _)

theorem label_inj (hi' : i < (enumerate S r d).length) (hj : j < (enumerate S r d).length) :
    label S r d i = label S r d j ↔ i = j := by
  rw [label_eq hi', label_eq hj]
  exact (enumerate_nodup S r d).getElem_inj_iff

theorem selected_label {p : ClockNode m} (hp : p ∈ S) :
    ∃ i < (enumerate S r d).length, label S r d i = ⟨m, p⟩ := by
  obtain ⟨i, hi', he⟩ := List.getElem_of_mem (selected_mem (r := r) (d := d) hp)
  exact ⟨i, hi', (label_eq hi').trans he⟩

noncomputable def start (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (z : ℕ → ℤ) (n i : ℕ) :=
  edgeTime z n (lo r d (label S r d i))

noncomputable def finish (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (z : ℕ → ℤ) (n i : ℕ) :=
  edgeTime z n (hi r d (label S r d i))

theorem start_zero (hS : S.Nonempty) (hd : m ≤ d) (hz : IsSchedule r (2^d) z) :
    start S r d z n 0 = 0 := by
  rw [start, label_eq (enumerate_pos hS), first_lo hd]
  apply Nat.eq_zero_of_le_zero
  by_cases hn : 0 < n
  · exact (edgeTime_le_iff hz.1 hn).mpr (mem_Ico.mp (hz.2 0)).1
  · exact (edgeTime_le z n r).trans (not_lt.mp hn)

theorem finish_last (hd : m ≤ d) (hz : IsSchedule r (2^d) z)
    (he : i + 1 = (enumerate S r d).length) : finish S r d z n i = n := by
  have hi' : i < (enumerate S r d).length := by omega
  rw [finish, label_eq hi', last_hi hd hi' he]
  apply le_antisymm (edgeTime_le _ _ _)
  by_contra! h
  have hlo := (edgeTime_le_iff hz.1 h).mp le_rfl
  exact hlo.not_gt (mem_Ico.mp (hz.2 _)).2

theorem start_le_finish : start S r d z n i ≤ finish S r d z n i :=
  edgeTime_mono z n (lo_lt_hi _ _ _).le

theorem finish_next (hd : m ≤ d) (hi' : i+1 < (enumerate S r d).length) :
    finish S r d z n i = start S r d z n (i+1) := by
  rw [finish, start, label_eq (by omega : i < (enumerate S r d).length),
    label_eq hi', next_eq hd hi']

theorem times_label (hz : Monotone z) :
    times z n (block r d (label S r d i).2) = Ico (start S r d z n i) (finish S r d z n i) :=
  times_edges hz n r d _

/-- The root is its own parent for the trivial one-block partition. -/
def leafParent : Leaf → Leaf
  | ⟨0,p⟩ => ⟨0,p⟩
  | ⟨j+1,p⟩ => ⟨j,clockParent p⟩

noncomputable def leafClock (K : ℝ → ℝ) (U : ℕ → ℝ) (r : ℤ) (d : ℕ) (a : Leaf) (t : ℕ) :=
  blockClock K (block r d (leafParent a).2) (U t)

noncomputable def scanWidth (S : Finset (ClockNode m)) (r : ℤ) (d i : ℕ) : ℝ :=
  width d (label S r d i).1

theorem scanWidth_pos : 0 < scanWidth S r d i := Nat.cast_pos.mpr (width_pos _ _)

theorem scanWidth_next (hd : m ≤ d) (hi' : i+1 < (enumerate S r d).length) :
    scanWidth S r d i ≤ 2 * scanWidth S r d (i+1) ∧
      scanWidth S r d (i+1) ≤ 2 * scanWidth S r d i := by
  unfold scanWidth
  rw [label_eq (by omega : i < (enumerate S r d).length), label_eq hi']
  exact_mod_cast next_widths hd hi'

/-- The clock and spacing of each sparse label meet the variable scan
hypotheses. -/
theorem scan_valid {K : ℝ → ℝ} {c : ℝ} (hK : ∀ x, 0 ≤ K x) (hc : 0 < c)
    (hC : ∀ x, K x ≤ c / 2) (hS : S.Nonempty) (hd : m ≤ d) (hz : IsSchedule r (2^d) z)
    (U : ℕ → ℝ) (n : ℕ) :
    SparseScan.Valid (fun i => leafClock K U r d (label S r d i))
      (fun i => c * scanWidth S r d i) (start S r d z n) (finish S r d z n)
      (enumerate S r d).length := by
  refine ⟨?_, start_zero hS hd hz, fun _ _ => start_le_finish, fun _ hi' => finish_next hd hi'⟩
  intro i _
  have hw : 1 ≤ scanWidth S r d i := Nat.one_le_cast.mpr (width_pos _ _)
  refine ⟨mul_pos hc (zero_lt_one.trans_le hw), fun _ => blockClock_nonneg hK _ _, ?_⟩
  intro t
  unfold leafClock blockClock
  apply expect_le (block_nonempty _ _ _)
  intro a _
  unfold cellClock
  linarith only [hC (U t - a), hC (U t - (a+1 : ℤ)), le_mul_of_one_le_right hc.le hw]

/-- The cut obtained when a selected label is scanned uses the same
clock and boundaries as the canonical cut of that node. -/
theorem scan_cut {p : ClockNode (j+1)} (he : label S r d i = ⟨j+1, p⟩)
    (K : ℝ → ℝ) (U : ℕ → ℝ) (c : ℝ) :
    ClockCut.cut (leafClock K U r d (label S r d i)) (c * scanWidth S r d i)
      (start S r d z n i) (finish S r d z n i) =
      canonicalCuts K U z n r d c (j+1) p := by
  unfold scanWidth start finish
  rw [he, canonicalCuts]
  rfl

end KiwiLean.P5a.SparseGrid
