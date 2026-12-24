module

public import KiwiLean.P5a.SparseConcentration

/-! # Concentration for a change of precision

Two self-delimited words specify the fine and coarse comparisons
separately. The predictable difference policy takes fresh-step
differences *before* squaring, preserving the refinement variance gain. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid SparseReplay
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n : ℕ} {r : ℤ} {c c' ρ : ℝ} {z : ℕ → ℤ}

/-- The root needs no code bits in the density range of FineEstimates. -/
theorem ClockLaw.rounded_root (h : ClockLaw X μ) (hn : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 0 < log n) (hρ : (log n)^(3/2:ℝ) ≤ ρ)
    (hz : IsSchedule r (2^d) z) (R : ℕ → ℝ) (p : ClockNode 0) :
    ⌊density (clock μ (X 0)) R z n r d 0 p / ρ^(2/3:ℝ)⌋ = 0 := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  let D := density (clock μ (X 0)) R z n r d
  have hpos : 0 < ρ := (rpow_pos_of_pos hL (3/2:ℝ)).trans_le hρ
  have hb : log n ≤ ρ^(2/3:ℝ) := by
    have hh := rpow_le_rpow (by positivity) hρ (by norm_num : (0:ℝ) ≤ 2/3)
    rw [← rpow_mul hL.le, show (3/2:ℝ)*(2/3) = 1 by norm_num, rpow_one] at hh
    exact hh
  have hnon : 0 ≤ clockMass μ X := by simpa [clockMass] using sum_clock_le h.square h.centered 0 ∅
  have hmean : (𝔼 q, D 0 q) ≤ clockMass μ X := by
    refine (density_root (S := R) (n := n) (sum_clock_le h.square h.centered) hz).trans ?_
    rw [div_le_iff₀ (by positivity), mul_comm (clockMass μ X)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hnon
  have he : (𝔼 q, D 0 q) = D 0 p := by
    rw [← Fintype.expect_const (ι := ClockNode 0) (D 0 p)]
    exact expect_congr rfl fun q _ => congrArg (D 0) (Subsingleton.elim q p)
  rw [he] at hmean
  apply Int.floor_eq_zero_iff.mpr
  exact ⟨div_nonneg (density_nonneg hK _ _) (by positivity),
    (div_lt_one (by positivity)).mpr ((hmean.trans_lt hM).trans_le hb)⟩

namespace SparseReplay

noncomputable def deltaPolicy (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (c c' : ℝ) (l l' : Streams)
    (a : ClockNode m → ℝ) :=
  (comparePolicy μ X S r d c' l' a).minus (comparePolicy μ X S r d c l a)

theorem delta_variance (h : ClockLaw X μ)
    (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hc' : 0 < c') (hC' : ∀ x, clock μ (X 0) x ≤ c'/2)
    (hm : m+1 < d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := fun b => streams μ X S r d b z n ω
    let R := walk (sample X ω)
    let T := fun b => comparisonIncrement μ (X 0) R z n r d b (m := m+1)
    (deltaPolicy μ X S r d c c' (l c) (l c') a).variance μ X n ω =
      frozenVariance μ (X 0) n (fun t y => ∑ p ∈ S, a p * (T c' p t y - T c p t y)) := by
  intro l R T
  unfold MovingPolicy.variance MovingPolicy.varianceAt frozenVariance
  refine sum_congr rfl fun t _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [deltaPolicy, MovingPolicy.eval_minus]
  have h₁ := compare_eval h hc' hC' hm hz S a n t ω (X 0 x)
  have h₂ := compare_eval h hc hC hm hz S a n t ω (X 0 x)
  apply congrArg (fun u : ℝ => u^2)
  exact (congrArg₂ (· - ·) h₁ h₂).trans (by simp only [T,R,mul_sub,sum_sub_distrib])

theorem delta_sum (h : ClockLaw X μ)
    (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hc' : 0 < c') (hC' : ∀ x, clock μ (X 0) x ≤ c'/2)
    (hm : m+1 < d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (n : ℕ) (ω : Ω) :
    let l := fun b => streams μ X S r d b z n ω
    let R := walk (sample X ω)
    let T := fun b => comparisonTree μ (X 0) R z n r d b (m+1)
    ∑ t ∈ range n, (deltaPolicy μ X S r d c c' (l c) (l c') a).obs μ X t ω =
      width d (m+1) * ∑ p ∈ S, a p * (T c' p - T c p) := by
  intro l R T
  have h₁ := compare_sum h hc' hC' hm hz S a n ω
  have h₂ := compare_sum h hc hC hm hz S a n ω
  simp only [MovingPolicy.obs, deltaPolicy, MovingPolicy.eval_minus, sum_sub_distrib]
  exact (congrArg₂ (· - ·) h₁ h₂).trans (by simp only [T,R,mul_sub,sum_sub_distrib])

end SparseReplay

theorem ClockLaw.sparse_refine_event (h : ClockLaw X μ) (hn : 2 ≤ n)
    (hm : m+1 < d) (hρ : 0 < ρ) (hc' : 0 < c') (hC' : ∀ x, clock μ (X 0) x ≤ c'/2)
    (hcc : c' ≤ c) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      ∀ z, IsSchedule r (2^d) z → ∀ S : Finset (ClockNode (m+1)),
        let R := walk (sample X ω)
        let D := density (clock μ (X 0)) R z n r d
        let a := weights ρ D S
        let L := fun b => pack ρ b D S r d (streams μ X S r d b z n ω)
        let U := ((PolicyCode.pair (L c', L c)).length : ℝ) + log n
        let w := (width d (m+1) : ℝ)
        let T := fun b => comparisonIncrement μ (X 0) R z n r d b (m := m+1)
        let V := fun b => comparisonTree μ (X 0) R z n r d b (m+1)
        (∀ p, ⌊D 0 p / ρ^(2/3:ℝ)⌋ = 0) →
        ∀ v : ℝ, frozenVariance μ (X 0) n (fun t y => ∑ p ∈ S,
          a p * (T c' p t y - T c p t y)) ≤ v →
        |w * ∑ p ∈ S, a p * (V c' p - V c p)| ≤ 56 * (√(v*U) + 4*(8*w)*U) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hc := hc'.trans_le hcc
  have hC (x) := (hC' x).trans (div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 2))
  let w := (width d (m+1) : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  let P := fun u : List Bool × List Bool =>
    (fromWord μ X (m+1) r d ρ c' u.1).minus (fromWord μ X (m+1) r d ρ c u.2)
  obtain ⟨E,hE,he⟩ := h.moving_policy_code hn PolicyCode.pair PolicyCode.pair_injective
    P (fun _ => 8*w) (fun _ => MovingPolicy.predictable_minus
      (compare_predictable h _ _ _ _ _ _ _) (compare_predictable h _ _ _ _ _ _ _))
    (fun _ => by positivity)
  refine ⟨E,hE,?_⟩
  intro ω hω z hz S R D a L U W T V hroot v hv
  let l := fun b => streams μ X S r d b z n ω
  have hf (b) : Fits ρ D S r d (l b) := fits_streams μ X S r d b z n ω hroot
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have ha : ∀ p ∈ S, |a p| ≤ 2 := weights_bound hρ (density_nonneg hK)
  have hp : P (L c', L c) = deltaPolicy μ X S r d c c' (l c) (l c') a := by
    dsimp only [P,L,deltaPolicy,a,l]
    rw [fromWord_pack μ X c' (hf c'), fromWord_pack μ X c (hf c)]
  have hh := he ω hω (L c', L c)
  rw [hp] at hh
  have hw' (t) (_ : t < n) :
      (deltaPolicy μ X S r d c c' (l c) (l c') a).width t ω ≤ 8*w := by
    rw [deltaPolicy, MovingPolicy.width_minus]
    exact (add_le_add (compare_width h hc' hC' hm S r (l c') a ha t ω)
      (compare_width h hc hC hm S r (l c) a ha t ω)).trans_eq (by unfold w; ring)
  have hv' := (delta_variance h hc hC hc' hC' hm hz S a n ω).trans_le hv
  rw [← delta_sum h hc hC hc' hC' hm hz S a n ω]
  exact hh hw' v hv'

end KiwiLean.P5a
