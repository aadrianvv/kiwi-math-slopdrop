module

public import KiwiLean.P5a.MovingGrouped
public import KiwiLean.P5a.ClockSeparationBasic
public import KiwiLean.P5a.FineMean

/-! # One moving-variance event for all fine clock levels

The levels, times, targets and density may all be selected from the
realized path. We only take a union over depths and dyadic densities,
not over schedules or targets. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real Filter ClockGrid MovingPieces

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n : ℕ} {r : ℤ} {ρ B C : ℝ}

/-- Spatial order on one level, independent of the schedule. -/
theorem ClockGrid.ordered_level (r : ℤ) (hm : m ≤ d) :
    ∃ f : ℕ → ClockNode m,
      (∀ i j, i < j → j < 2^m →
        left r d (f i) + width d m ≤ left r d (f j)) ∧
      ∀ g : ClockNode m → ℝ, (∑ i ∈ range (2^m), g (f i)) = ∑ p, g p := by
  let L := (univ : Finset (ClockNode m)).toList.mergeSort
    (fun p q => decide (left r d p ≤ left r d q))
  have hl : L.length = 2^m := by
    unfold L
    rw [List.length_mergeSort, length_toList, card_univ]
    unfold ClockNode
    rw [Fintype.card_pi_const, Fintype.card_bool]
  have hnodup : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  have hsort : L.Pairwise (fun p q => left r d p ≤ left r d q) := by
    have h := List.pairwise_mergeSort
      (le := fun p q : ClockNode m => decide (left r d p ≤ left r d q))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      (univ : Finset (ClockNode m)).toList
    simpa only [L, decide_eq_true_eq] using h
  let f (i : ℕ) := if hi : i < L.length then L[i] else fun _ => false
  have hf (i : ℕ) (hi : i < L.length) : f i = L[i] := dite_eq_left hi
  refine ⟨f, ?_, ?_⟩
  · intro i j hij hj
    rw [← hl] at hj
    have hi := hij.trans hj
    rw [hf i hi, hf j hj]
    have h₁ := List.pairwise_iff_getElem.mp hsort _ _ hi hj hij
    have h₂ := block_separated (r := r) hm
      (show L[i] ≠ L[j] from fun e => hij.ne (hnodup.getElem_inj_iff.mp e))
    have := width_pos d m
    omega
  · intro g
    rw [← hl]
    refine sum_bij (fun i _ => f i) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj he
      rw [hf i (mem_range.mp hi), hf j (mem_range.mp hj)] at he
      exact hnodup.getElem_inj_iff.mp he
    · intro p _
      have hp : p ∈ L := by simp [L]
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
      exact ⟨i, mem_range.mpr hi, (hf i hi).trans he⟩

/-- Node-indexed version of the variance bound. The positions of both
targets are required only on the assigned times of each node. -/
def ClockGrid.LevelVariance (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ)
    (n : ℕ) (r : ℤ) (d m : ℕ) (ρ B : ℝ) : Prop :=
  ∀ (z : ℕ → ℤ) (_ : Monotone z) (D : ClockNode m → ℝ)
      (U V : ClockNode m → ℕ → ℝ),
    (∀ p, D p ∈ Set.Icc (0:ℝ) 1) →
    (∀ p, Monotone (U p)) →
    (∀ p, ∀ t ∈ times z n (block r d p),
      U p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ))) →
    (∀ p, ∀ t ∈ times z n (block r d p),
      V p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ))) →
    (∀ p, ∀ t ∈ times z n (block r d p), |U p t - V p t| ≤ (width d m : ℝ) * D p) →
    ∑ p, varianceSum μ Y S (U p) (V p) (startTime z n r d p) (endTime z n r d p) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (width d m : ℝ) *
      (2 * ∑ p, D p * nodeMass (clock μ Y) S z n r d p +
       (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4))

private theorem level_of_grid {Y : Ω → ℝ} {S : ℕ → ℝ}
    {f : ℕ → ClockNode m}
    (ho : ∀ i j, i < j → j < 2^m → left r d (f i) + width d m ≤ left r d (f j))
    (hs : ∀ g : ClockNode m → ℝ, (∑ i ∈ range (2^m), g (f i)) = ∑ p, g p)
    (hg : GridVariance μ Y S (fun i => left r d (f i)) (d-m) (2^m) (2^d) n ρ B) :
    LevelVariance μ Y S n r d m ρ B := by
  intro z hz D U V hd hmono hu hv hsep
  let I := startTime (m := m) z n r d
  let J := endTime (m := m) z n r d
  have ht (p : ClockNode m) : times z n (block r d p) = Ico (I p) (J p) :=
    times_edges hz n r d p
  have hw : (width d m : ℝ) = (2:ℝ)^(d-m) := by simp [width]
  have h := hg (fun i => I (f i)) (fun i => J (f i)) (fun i => D (f i))
    (fun i => U (f i)) (fun i => V (f i))
    (fun _ _ => ⟨startTime_le_endTime _ _ _ _ _, edgeTime_le _ _ _⟩)
    (fun i j hij hj => edgeTime_mono z n (ho i j hij hj))
    (fun _ _ => hd _) (fun _ _ => (hmono _).monotoneOn _)
    (fun i _ t h => by rw [← hw]; exact hu _ _ (by rw [ht]; exact h))
    (fun i _ t h => by rw [← hw]; exact hv _ _ (by rw [ht]; exact h))
    (fun i _ t h => by rw [← hw]; exact hsep _ _ (by rw [ht]; exact h))
  have he (p : ClockNode m) :
      parentMass (clock μ Y) S (left r d p) (d-m) (I p) (J p) =
        nodeMass (clock μ Y) S z n r d p := by
    rw [nodeMass, ht]
    simp only [parentMass, nodeClock, block, width, Nat.cast_pow, Nat.cast_ofNat]
  rw [hs (fun p => varianceSum μ Y S (U p) (V p) (I p) (J p)),
      hs (fun p => D p * parentMass (clock μ Y) S (left r d p) (d-m) (I p) (J p))] at h
  simp only [he] at h
  simpa only [hw, Nat.cast_pow, Nat.cast_ofNat, I, J] using h

theorem ClockLaw.moving_level (h : ClockLaw X μ) (hn : 2 ≤ n) (hm : m ≤ d)
    (hL : log n ≤ (2:ℝ)^m) (hρ : 1 ≤ ρ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ ((d:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * ρ →
      LevelVariance μ (X 0) (walk (sample X ω)) n r d m ρ (movingConstant μ X C) := by
  obtain ⟨f,ho,hs⟩ := ordered_level r hm
  obtain ⟨E,hE,he⟩ := h.moving_grid_variance (m := d-m) (N := 2^m) (H := 2^d) (r := r)
    (A := fun i => left r d (f i)) hn (one_le_pow₀ (by decide)) hρ (width_mul hm).symm
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hL) hC hc
    (fun _ _ => block_subset hm _) ho
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), ?_⟩
  · exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le d m)) _
  intro ω hω hocc
  apply level_of_grid ho hs
  exact he ω hω (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hocc)

end KiwiLean.P5a
