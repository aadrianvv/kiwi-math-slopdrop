module

public import KiwiLean.P5a.SparseComparison
public import KiwiLean.P5a.SparsePacket

/-! # Concentration for the realized, compressed sparse comparisons

All finite bit strings index predictable policies. Exact replay for a
feasible code identifies both its observation sum and its fresh-step
variance, without conditioning on a choice made from the whole path. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid SparseGrid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n : ℕ} {r : ℤ} {c ρ : ℝ} {z : ℕ → ℤ}

namespace SparseReplay

noncomputable def comparisonTree (μ : Measure Ω) (Y : Ω → ℝ) (R : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) :=
  canonicalComparison μ Y R z n r d c (canonicalNoise μ Y R z n r d c)

theorem compare_sum (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hm : m+1 < d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := streams μ X S r d c z n ω
    let R := walk (sample X ω)
    ∑ t ∈ range n, (comparePolicy μ X S r d c l a).obs μ X t ω =
      width d (m+1) * ∑ p ∈ S, a p * comparisonTree μ (X 0) R z n r d c (m+1) p := by
  intro l R
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have he (t) : (comparePolicy μ X S r d c l a).obs μ X t ω =
      ∑ p ∈ S, a p * comparisonIncrement μ (X 0) R z n r d c p t (R (t+1) - R t) := by
    have hh : R (t+1) - R t = X t ω := by simp [R, walk, sum_range_succ, sample]
    rw [hh]
    exact compare_eval h hc hC hm hz S a n t ω (X t ω)
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, comparisonIncrement_sum hK hc hC hz.1 hm p, comparisonTree]
  ring

theorem compare_variance (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hm : m+1 < d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := streams μ X S r d c z n ω
    let R := walk (sample X ω)
    (comparePolicy μ X S r d c l a).variance μ X n ω =
      frozenVariance μ (X 0) n (fun t y => ∑ p ∈ S,
        a p * comparisonIncrement μ (X 0) R z n r d c p t y) := by
  intro l R
  unfold MovingPolicy.variance MovingPolicy.varianceAt frozenVariance
  refine sum_congr rfl fun t _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  exact congrArg (fun u : ℝ => u^2) (compare_eval h hc hC hm hz S a n t ω (X 0 x))

theorem fits_streams (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) (ω : Ω)
    {D : ClockTree} (hroot : ∀ p, ⌊D 0 p / ρ^(2/3:ℝ)⌋ = 0) :
    Fits ρ D S r d (streams μ X S r d c z n ω) :=
  ⟨hroot, SparseScan.records_length, SparseScan.records_length⟩

noncomputable def fromWord (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (m : ℕ) (r : ℤ) (d : ℕ) (ρ c : ℝ) (u : List Bool) :=
  let P := unpack m ρ c r d u
  comparePolicy μ X P.1 r d c P.2.2 P.2.1

theorem fromWord_pack (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ)
    {S : Finset (ClockNode m)} {D : ClockTree} {l : Streams} (hv : Fits ρ D S r d l) :
    fromWord μ X m r d ρ c (pack ρ c D S r d l) =
      comparePolicy μ X S r d c l (weights ρ D S) := by
  unfold fromWord
  rw [unpack_pack hv]

end SparseReplay
open SparseReplay

/-- A single code event for all sparse subsets and schedules, charged
at the exact length of their compressed description. The variance is
the frozen expression bounded by `LevelVariance.weighted_adjacent`. -/
theorem ClockLaw.sparse_compare_event (h : ClockLaw X μ) (hn : 2 ≤ n)
    (hm : m+1 < d) (hρ : 0 < ρ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      ∀ z, IsSchedule r (2^d) z → ∀ S : Finset (ClockNode (m+1)),
        let R := walk (sample X ω)
        let D := density (clock μ (X 0)) R z n r d
        let a := weights ρ D S
        let l := streams μ X S r d c z n ω
        let U := ((pack ρ c D S r d l).length : ℝ) + log n
        let w := (width d (m+1) : ℝ)
        (∀ p, ⌊D 0 p / ρ^(2/3:ℝ)⌋ = 0) →
        ∀ v : ℝ, frozenVariance μ (X 0) n (fun t y => ∑ p ∈ S,
          a p * comparisonIncrement μ (X 0) R z n r d c p t y) ≤ v →
        |w * ∑ p ∈ S, a p * comparisonTree μ (X 0) R z n r d c (m+1) p| ≤
          56 * (√(v*U) + 4*(4*w)*U) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let w := (width d (m+1) : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  obtain ⟨E,hE,he⟩ := h.moving_policy_code hn (fun u : List Bool => u)
    (fun _ _ h => h) (fromWord μ X (m+1) r d ρ c) (fun _ => 4*w)
    (fun _ => compare_predictable h _ _ _ _ _ _ _) (fun _ => by positivity)
  refine ⟨E,hE,?_⟩
  intro ω hω z hz S R D a l U W hroot v hv
  have hf : Fits ρ D S r d l := fits_streams μ X S r d c z n ω hroot
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have ha : ∀ p ∈ S, |a p| ≤ 2 := weights_bound hρ (density_nonneg hK)
  have hh := he ω hω (pack ρ c D S r d l)
  rw [fromWord_pack μ X c hf] at hh
  have hv' := (compare_variance h hc hC hm hz S a n ω).trans_le hv
  have hb := hh (fun t _ => compare_width h hc hC hm S r l a ha t ω) v hv'
  rw [← compare_sum h hc hC hm hz S a n ω]
  exact hb

end KiwiLean.P5a
