module

public import KiwiLean.P5a.SparseLeavesTime
public import KiwiLean.P5a.DensePolicy
public import KiwiLean.P5a.ClockCorrectionFine

/-! # Predictable replay of canonical targets on selected leaves

The spatial grid and a fixed list of skip/keep counts suffice to decide
activity and position from the past. The monotone schedule is an input
to the encoder only; it is not supplied to the decoder. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open MeasureTheory Finset ClockGrid SparseGrid

abbrev Records := List (ℕ × ℕ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n : ℕ} {r : ℤ} {c : ℝ} {z : ℕ → ℤ}

noncomputable def indexOf (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (p : ClockNode m) : ℕ :=
  if hp : p ∈ S then Classical.choose (selected_label (r := r) (d := d) hp) else 0

theorem indexOf_spec {S : Finset (ClockNode m)} {p : ClockNode m} (hp : p ∈ S)
    (r : ℤ) (d : ℕ) :
    indexOf S r d p < (enumerate S r d).length ∧ label S r d (indexOf S r d p) = ⟨m,p⟩ := by
  rw [indexOf, dite_eq_left hp]
  exact Classical.choose_spec (selected_label (r := r) (d := d) hp)

noncomputable def source (S : Finset (ClockNode m)) (r : ℤ) (d i : ℕ) : Finset ℤ :=
  block r d (leafParent (label S r d i)).2

noncomputable def spacing (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (c : ℝ) (i : ℕ) :=
  c * scanWidth S r d i

noncomputable def encode (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) (ω : Ω) : Records :=
  SparseScan.records (DensePolicy.P μ X (source S r d) ω) (spacing S r d c)
    (SparseGrid.start S r d z n) (finish S r d z n) (enumerate S r d).length

def live (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (l : Records) (p : ClockNode m) (t : ℕ) (ω : Ω) : Prop :=
  DenseDecode.active (DensePolicy.P μ X (source S r d) ω) (spacing S r d c) l (indexOf S r d p) t

noncomputable def position (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (l : Records) (p : ClockNode m) (t : ℕ) (ω : Ω) : ℝ :=
  left r d p + width d m *
    DenseDecode.target (DensePolicy.P μ X (source S r d) ω) (spacing S r d c) l (indexOf S r d p) t

theorem measurable_live (h : ClockLaw X μ) (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ)
    (c : ℝ) (l : Records) (p : ClockNode m) (t : ℕ) :
    MeasurableSet[walkPast h.meas t] {ω | live μ X S r d c l p t ω} :=
  @DenseDecode.measurable_active t (spacing S r d c) l Ω
    (walkPast h.meas t) (DensePolicy.P μ X (source S r d)) (DensePolicy.measurable_P h _) _

theorem measurable_position (h : ClockLaw X μ) (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ)
    (c : ℝ) (l : Records) (p : ClockNode m) (t : ℕ) :
    Measurable[walkPast h.meas t] (position μ X S r d c l p t) := by
  have hh := @DenseDecode.measurable_target t (spacing S r d c) l Ω
    (walkPast h.meas t) (DensePolicy.P μ X (source S r d)) (DensePolicy.measurable_P h _)
    (indexOf S r d p)
  exact measurable_const.add (measurable_const.mul hh)

theorem position_bounds (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (l : Records) (p : ClockNode m) (t : ℕ) (ω : Ω) :
    position μ X S r d c l p t ω ∈
      Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)) := by
  have hw := Nat.cast_nonneg (α := ℝ) (width d m)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw DenseDecode.target_bounds.1),
    add_le_add_right (mul_le_of_le_one_right hw DenseDecode.target_bounds.2) _⟩

/-- On the recorded trajectory, the decoder returns the canonical cut
and the exact clipped elapsed-clock position on that cut. -/
theorem decode (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hd : m+1 ≤ d) (hz : IsSchedule r (2^d) z) {S : Finset (ClockNode (m+1))}
    {p : ClockNode (m+1)} (hp : p ∈ S) (n t : ℕ) (ω : Ω) :
    let l := encode μ X S r d c z n ω
    let K := clock μ (X 0)
    let R := walk (sample X ω)
    let J := canonicalCuts K R z n r d c (m+1) p
    (live μ X S r d c l p t ω ↔ t ∈ J) ∧
      (t ∈ J → position μ X S r d c l p t ω = canonicalTarget K R z n r d c (m+1) p t) := by
  intro l K R J
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  obtain ⟨hi,he⟩ := indexOf_spec hp r d
  have hv := (scan_valid hK hc hC (show S.Nonempty from ⟨p,hp⟩) hd hz R n).matches_records
  have hcut := scan_cut (z := z) (n := n) he K R c
  constructor
  · exact (hv.active_iff hi t).trans (iff_of_eq (congrArg (fun I => t ∈ I) hcut))
  intro ht
  have hf := hv.target_eq hi (t := t) (by rw [hcut]; exact ht)
  have heq : DenseDecode.target (DensePolicy.P μ X (source S r d) ω)
      (spacing S r d c) l (indexOf S r d p) t = canonicalFraction K R z n r d c (m+1) p t := by
    refine hf.trans ?_
    unfold scanWidth SparseGrid.start finish
    rw [he, canonicalFraction]
    rfl
  unfold position canonicalTarget
  rw [heq]

end KiwiLean.P5a.SparseReplay
