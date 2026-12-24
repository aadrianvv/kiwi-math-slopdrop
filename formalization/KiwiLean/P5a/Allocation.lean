module

public import KiwiLean.P5a.AllocationBounds

/-! Sum the row recurrence and split the noise into disjoint query bands
and unqueried reserved ranks. -/
@[expose] public section

namespace KiwiLean.P5a.Query.Window

open Finset

variable {k m h i : ℕ} {δ u : ℝ} (w : Window k m h δ) {x : Grid → ℕ}

private theorem rowNoise_grid (x : Grid → ℕ) (b : Fin (2*m+1)) (i : ℕ) :
    rowNoise b (gridRows m (fun p y => y p) i x) = ∑ j ∈ Icc 1 (2*m),
      if j ≤ b.val then (x (i,j) : ℝ) - 1 else 0 := by
  unfold rowNoise
  refine sum_bij (fun j _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_Icc.mpr ⟨by omega, j.isLt⟩
  · intro a _ b _ he
    exact Fin.ext (Nat.succ.inj he)
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    exact ⟨⟨j-1, by omega⟩, mem_univ _, by simp [hj₁]⟩
  · intro j _
    rfl

/-- On a good transcript, the sum of all allocated roots equals the
initial count plus the total noise of the reserved trees. -/
theorem sum_child_grid (hg : w.good u x) (hu : u ≤ m) :
    (∑ i ∈ range k, (w.child u x i : ℝ)) =
    m + ∑ p ∈ box k m, if p.2 ≤ w.reserve u x p.1 then (x p : ℝ) - 1 else 0 := by
  have hrow (i : ℕ) (hi : i < k) :
      (w.child u x i : ℝ) = ((w.count u x i : ℝ) - w.count u x (i+1)) +
        ∑ j ∈ Icc 1 (2*m), if j ≤ w.reserve u x i then (x (i,j) : ℝ) - 1 else 0 := by
    let b := stoppedPrefix m (w.curve x) u i (w.count u x i)
    have he : (w.count u x (i+1) : ℝ) = (b.val : ℝ) +
        rowNoise b (gridRows m (fun p y => y p) i x) := reservedGeneration_eq _ _
    rw [rowNoise_grid, show b.val = w.reserve u x i from rfl] at he
    rw [child, ite_eq_left hg, Nat.cast_sub (w.reserve_le hg hu hi), he]
    ring
  rw [sum_congr rfl (fun i hi => hrow i (mem_range.mp hi)), sum_add_distrib,
    sum_range_sub' (fun i => (w.count u x i : ℝ)), w.count_end,
    show w.count u x 0 = m from rfl, Nat.cast_zero, sub_zero, box, sum_product]

open Classical in
/-- The array partitions into the disjoint query bands and remaining cells.
The partition is allowed to depend on the realized array. -/
theorem sum_grid_eq (x : Grid → ℕ) (f : Grid → ℝ) :
    (∑ p ∈ box k m, f p) =
    (∑ i ∈ range (scanLength h), ∑ j, f (w.schedule.read i (w.schedule.plan.run i x) j)) +
    ∑ p ∈ box k m, if w.queried x p then 0 else f p := by
  classical
  let B (i : ℕ) := univ.map (w.schedule.read i (w.schedule.plan.run i x))
  let Q := (range (scanLength h)).biUnion B
  have hB (i : ℕ) (p : Grid) : p ∈ B i ↔ p ∈ w.schedule.plan.cells i x := by
    simp only [B, mem_map, mem_univ, true_and]
    rfl
  have hQ (p : Grid) : p ∈ Q ↔ w.queried x p := by
    simp only [Q, mem_biUnion, mem_range, hB, queried]
  have hsub : Q ⊆ box k m := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := (hQ p).mp hp
    obtain ⟨h₁, h₂, h₃, _⟩ := w.schedule.inside_final hi le_rfl x hpi
    exact mem_product.mpr ⟨mem_range.mpr h₁, mem_Icc.mpr ⟨h₂, h₃⟩⟩
  have hd : (↑(range (scanLength h)) : Set ℕ).PairwiseDisjoint B := by
    have hu := w.schedule.disjoint (w.pos.trans_le w.roots) w.amplitude
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hpi := (hB i p).mp hp
    have hpj := (hB j p).mp hq
    rcases lt_or_gt_of_ne hne with he | he
    · exact Set.disjoint_left.mp (hu x i j he (mem_range.mp hj)) hpi hpj
    · exact Set.disjoint_left.mp (hu x j i he (mem_range.mp hi)) hpj hpi
  rw [← sum_sdiff (f := f) hsub, add_comm, sum_biUnion hd]
  congr 1
  · exact sum_congr rfl fun i _ => sum_map _ _ _
  · rw [show box k m \ Q = (box k m).filter (fun p => p ∉ Q) by ext; simp, sum_filter]
    exact sum_congr rfl fun p _ => by simp [hQ, ite_not]

include w in
theorem tolerance_le (hu : u ≤ m / (100 * (k : ℝ))) : u ≤ m :=
  hu.trans (div_le_self (by positivity) (by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast w.pos
    linarith))

/-- A query lies wholly in the reserved region if its recorded bit is true.
Otherwise it lies beyond the active roots. -/
theorem cell_location (hg : w.good u x) (hu : u ≤ m / (100 * (k : ℝ)))
    (hi : i < scanLength h) {p : Grid} (hp : p ∈ w.schedule.plan.cells i x) :
    if w.chosen x (w.schedule.level i) (w.schedule.label i) then
      p.2 ≤ w.reserve u x p.1 else w.count u x p.1 < p.2 := by
  obtain ⟨hr, _, _, hb⟩ := w.schedule.inside_final hi hi.le x hp
  have hk := Nat.cast_pos (α := ℝ) |>.mpr w.pos
  have hj : w.schedule.level i < h := scanLevel_lt hi
  have hcut : 100 / (k : ℝ) ≤ δ * width (w.schedule.level i) := by
    rw [div_le_iff₀ hk]
    linarith only [w.cut _ hj]
  rw [← Nat.cast_succ] at hb
  rw [w.reserve_eq hg (w.tolerance_le hu) hr]
  exact band.grid_reservation hr hb (Nat.cast_pos.mpr (w.pos.trans_le w.roots)) w.amplitude
    hj w.slope hcut ((hg p.1 hr).trans hu)

/-- The part of the reserved noise from a single band is exactly the
positive part of its observed sum, including the zero case. -/
theorem band_contribution (hg : w.good u x) (hu : u ≤ m / (100 * (k : ℝ)))
    (hi : i < scanLength h) :
    (∑ j, let p := w.schedule.read i (w.schedule.plan.run i x) j
          if p.2 ≤ w.reserve u x p.1 then (x p : ℝ) - 1 else 0) =
      w.schedule.plan.reward (fun p y => y p) i x := by
  let e := w.schedule.read i (w.schedule.plan.run i x)
  let Q := bandSum (bandSize k m δ i) (fun j => x (e j))
  have recd : w.chosen x (w.schedule.level i) (w.schedule.label i) = true ↔ 0 < Q :=
    w.schedule.recorded hi x
  have hc (j) : e j ∈ w.schedule.plan.cells i x := ⟨j, rfl⟩
  change (∑ j, if (e j).2 ≤ w.reserve u x (e j).1 then (x (e j) : ℝ) - 1 else 0) = max Q 0
  by_cases hQ : 0 < Q
  · rw [max_eq_left hQ.le]
    apply sum_congr rfl
    intro j _
    have hloc := w.cell_location hg hu hi (hc j)
    rw [ite_eq_left (recd.mpr hQ)] at hloc
    exact ite_eq_left hloc
  · rw [max_eq_right (le_of_not_gt hQ)]
    apply sum_eq_zero
    intro j _
    have hloc := w.cell_location hg hu hi (hc j)
    rw [ite_eq_right (mt recd.mp hQ)] at hloc
    have hr := (w.schedule.inside_final hi hi.le x (hc j)).1
    exact ite_eq_right (not_le.mpr ((w.reserve_le hg (w.tolerance_le hu) hr).trans_lt hloc))

open Classical in
/-- The successful split gains all positive query rewards and a remaining
sum over the unqueried reserved ranks. -/
theorem sum_child (hg : w.good u x) (hu : u ≤ m / (100 * (k : ℝ))) :
    (∑ i ∈ range k, (w.child u x i : ℝ)) =
    m + (∑ i ∈ range (scanLength h), w.schedule.plan.reward (fun p y => y p) i x) +
      ∑ p ∈ box k m, if w.keep u p x then (x p : ℝ) - 1 else 0 := by
  classical
  rw [w.sum_child_grid hg (w.tolerance_le hu), w.sum_grid_eq x, add_assoc]
  apply congrArg ((m : ℝ) + ·)
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => w.band_contribution hg hu (mem_range.mp hi)
  · apply sum_congr rfl
    intro p _
    by_cases hp : w.queried x p <;> simp [hp, keep]

/-- The subforest used in a child is disjoint from every query. -/
theorem allocated_unqueried (hg : w.good u x) (hu : u ≤ m / (100 * (k : ℝ))) {p : Grid}
    (hr : w.reserve u x p.1 < p.2) (hc : p.2 ≤ w.count u x p.1) :
    ¬ w.queried x p := by
  rintro ⟨i, hi, hp⟩
  have hl := w.cell_location hg hu hi hp
  split at hl
  · exact hr.not_ge hl
  · exact hl.not_ge hc

end KiwiLean.P5a.Query.Window
