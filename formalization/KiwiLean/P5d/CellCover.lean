import KiwiLean.P5d.CellCount

/-! Any weak monotonicity set has a canonical compact-cell cover.
No regularity or measurability of the set itself is required. -/
namespace KiwiLean.P5d
open Finset Metric
open scoped ENNReal Classical
noncomputable section

variable {N i j d : ℕ} {u v : ↥unitInterval} {S : Set (↥unitInterval)}
    {f : WalkPath d}

theorem cell_subdivide (hu : u ∈ cell N i) {M : ℕ} (hM : 0 < M) :
    ∃ j < M, u ∈ cell (N*M) (M*i+j) := by
  let y := (M:ℝ) * ((N:ℝ)*(u:ℝ)-i)
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu.1)
  have hy' : y ≤ M := mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [hu.2])
  let j := min ⌊y⌋₊ (M-1)
  have hj : j < M := (min_le_right _ _).trans_lt (by omega)
  have hj' : (j:ℝ) ≤ y := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hj'' : y ≤ (j:ℝ)+1 := by
    rcases le_total ⌊y⌋₊ (M-1) with h|h
    · rw [show j = ⌊y⌋₊ from min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [show j = M-1 from min_eq_right h,Nat.cast_sub hM,Nat.cast_one,sub_add_cancel]
      exact hy'
  refine ⟨j,hj,?_⟩
  unfold cell
  simp only [Set.mem_ofPred_eq,Nat.cast_mul,Nat.cast_add]
  unfold y at hj' hj''
  constructor <;> linarith only [hj',hj'']

theorem cell_one (u : ↥unitInterval) : u ∈ cell 1 0 := by
  simpa only [cell,Set.mem_ofPred_eq,Nat.cast_one,Nat.cast_zero,one_mul,zero_add] using
    (show 0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 1 from u.property)

theorem cell_dist (hN : 0 < N) (hu : u ∈ cell N i) (hv : v ∈ cell N i) :
    dist u v ≤ 1/(N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  change dist (u:ℝ) (v:ℝ) ≤ _
  rw [Real.dist_eq,abs_le,← neg_div,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem cell_ediam (hN : 0 < N) (i : ℕ) :
    ediam (cell N i) ≤ ENNReal.ofReal (1/(N:ℝ)) := by
  refine ediam_le (fun _ hu _ hv ↦ ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (cell_dist hN hu hv)

theorem cell_gap (hN : 0 < N) (hij : i+2 ≤ j) (hu : u ∈ cell N i) (hv : v ∈ cell N j) :
    1/(N:ℝ) ≤ dist u v := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hh : (i:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast hij
  change _ ≤ dist (u:ℝ) (v:ℝ)
  rw [dist_comm,Real.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  rw [div_le_iff₀ hp]
  linarith only [hh,hu.2,hv.1]

def occupied (N : ℕ) (S : Set (↥unitInterval)) :=
  (range N).filter (fun i ↦ ∃ u ∈ S, u ∈ cell N i)

theorem occupied_cover (hN : 0 < N) (S : Set (↥unitInterval)) :
    S ⊆ ⋃ i : ↥(occupied N S), cell N i.val := by
  intro u hu
  obtain ⟨i,hi,hh⟩ := cell_subdivide (cell_one u) hN
  simp only [one_mul,mul_zero,zero_add] at hh
  exact Set.mem_iUnion.mpr ⟨⟨i,mem_filter.mpr ⟨mem_range.mpr hi,u,hu,hh⟩⟩,hh⟩

theorem occupied_le (hN : 0 < N) (h : MonotoneOn f S) :
    (occupied N S).card ≤ count N f := by
  have hex (i : ℕ) (hi : i ∈ occupied N S) : ∃ t ∈ S, t ∈ cell N i :=
    (mem_filter.mp hi).2
  choose! t ht hu using hex
  refine le_optimum (filter_subset _ _) ⟨t,hu,?_⟩
  intro i hi j hj hij
  exact h (ht i hi) (ht j hj) (cell_order hN (hu i hi) (hu j hj) hij)

#print axioms occupied_cover
#print axioms occupied_le
end
end KiwiLean.P5d
