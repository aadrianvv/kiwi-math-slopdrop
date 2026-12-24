module

public import KiwiLean.P5a.SparseResidual
public import KiwiLean.P5a.ScanBudget
public import KiwiLean.P5a.MovingSplit

/-! # Grouping the actual sparse charges by spatial depth

The retained-count charge on a leaf is exactly the corresponding
child/parent clock discrepancy divided by the leaf width. Thus it can
be paid directly from the same level errors used for the variance.
The disjoint skip intervals form a separate ordered comparison. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid

variable {m d n j i : ℕ} {r : ℤ} {ρ c C L B : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def keepPart (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (z : ℕ → ℤ) (n i : ℕ) :=
  let D := density K U z n r d
  let P := fun u => leafClock K U r d (label S r d u)
  SparseScan.keepError P (scanWidth S r d) (leafD D S r d)
    (SparseGrid.start S r d z n) (finish S r d z n) i

noncomputable def skipPart (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n i : ℕ) :=
  let P := fun u => leafClock K U r d (label S r d u)
  let a := SparseGrid.start S r d z n
  let b := finish S r d z n
  let s := spacing S r d c
  SparseScan.skipError P (scanWidth S r d) (SparseScan.ptr P s b)
    (SparseScan.stop P s a b) i

noncomputable def layerIds (S : Finset (ClockNode m)) (r : ℤ) (d j : ℕ) :=
  (range (enumerate S r d).length).filter fun i => (label S r d i).1 = j

noncomputable def grouped (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (F : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ layerIds S r d j, F i

theorem grouped_total (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ)
    (F : ℕ → ℝ) (hj : m ≤ j) :
    ∑ k ∈ range (j+1), grouped S r d F k =
      ∑ i ∈ range (enumerate S r d).length, F i := by
  simp only [grouped, layerIds, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hh : (label S r d i).1 ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((node_depth
      (mem_leaves.mp (label_mem (mem_range.mp hi))).1).trans hj))
  rw [sum_ite_eq, ite_eq_left hh]

theorem grouped_charge (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n j : ℕ) :
    grouped S r d (charge K U S r d c z n) j =
      grouped S r d (keepPart K U S r d z n) j +
      grouped S r d (skipPart K U S r d c z n) j := by
  unfold grouped
  rw [← sum_add_distrib]
  rfl

theorem keepPart_eq (hz : Monotone z) (hd : j+1 ≤ d) {p : ClockNode (j+1)}
    (hp : label S r d i = ⟨j+1,p⟩) :
    keepPart K U S r d z n i =
      |nodeMass K U z n r d p - ∑ t ∈ times z n (block r d p), parentClock K U r d p t| /
        width d (j+1) := by
  dsimp only [keepPart, SparseScan.keepError, SparseScan.interval, scanWidth, leafD]
  rw [← times_label hz, hp, abs_sub_comm, nodeMass_density K U z n r hd p]
  rfl

private noncomputable def nodeAt (j : ℕ) (a : Leaf) : ClockNode j :=
  if h : a.1 = j then h ▸ a.2 else fun _ => false

private theorem nodeAt_eq {a : Leaf} (h : a.1 = j) :
    a = (⟨j, nodeAt j a⟩ : Leaf) := by
  obtain ⟨k,p⟩ := a
  change k = j at h
  subst j
  simp [nodeAt]

/-- Every label at a given depth is charged at most once. -/
theorem grouped_keep (hz : Monotone z) (hd : j+1 ≤ d)
    (h : LevelErrors K U n r d j B) (S : Finset (ClockNode m)) :
    grouped S r d (keepPart K U S r d z n) (j+1) ≤ B / width d (j+1) := by
  classical
  obtain ⟨e,he,hmax⟩ := h z hz
  let f := fun i => nodeAt (j+1) (label S r d i)
  have heq (i) (hi : i ∈ layerIds S r d (j+1)) :
      label S r d i = ⟨j+1,f i⟩ := nodeAt_eq (mem_filter.mp hi).2
  have hi : Set.InjOn f (layerIds S r d (j+1)) := by
    intro i hi k hk hik
    apply (label_inj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hk).1)).mp
    rw [heq i hi, heq k hk, hik]
  have hw := Nat.cast_nonneg (α := ℝ) (width d (j+1))
  refine le_trans ?_ (div_le_div_of_nonneg_right he hw)
  rw [sum_div]
  refine sum_le_sum_of_injOn f hi (subset_univ _) ?_
    (fun p _ _ => div_nonneg (hmax p).1 hw)
  intro i hi'
  rw [keepPart_eq hz hd (heq i hi')]
  have h₁ := (hmax (f i)).2 _ _ (times_edges hz n r d (f i)).symm.subset
  rw [← times_edges hz n r d (f i)] at h₁
  exact div_le_div_of_nonneg_right h₁ hw

/-- All per-level comparisons combine into the exact input needed for
the signed record bound. The extra depth in the sum permits reusing a
single geometric estimate for the parent and child traversals. -/
theorem charge_of_groups (hC : 0 ≤ C) (hL : 1 ≤ L) (hρ : L^(3/2:ℝ) ≤ ρ)
    (hm : L^12 ≤ (2:ℝ)^m) (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ))
    (hfine : ∀ j ≤ m+1, L^4 ≤ (2:ℝ)^j →
      grouped S r d (charge K U S r d c z n) j ≤ C * (2:ℝ)^j * (√ρ * log (2*ρ)^4))
    (hcoarse : ∀ j ≤ m+1, (2:ℝ)^j < L^4 →
      grouped S r d (charge K U S r d c z n) j ≤ C * (2:ℝ)^j * (√(ρ*L)+L)) :
    ChargeBound K U S r d c z n ρ (8*C) := by
  unfold ChargeBound
  rw [← grouped_total S r d _ (Nat.le_succ m)]
  exact ScanBudget.sum_le_of_absorbed hC hL hρ hm hbase hfine hcoarse

end KiwiLean.P5a.SparseReplay
