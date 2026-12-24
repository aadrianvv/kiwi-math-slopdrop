module

public import KiwiLean.P5a.SparseFineCosts
public import KiwiLean.P5a.SparseRefineEvent

/-! # Concentration in per-parent units

The two estimates are in the units of the level mean, with all
transcript and clock-error costs replaced by their explicit bounds.
The remaining input is any bound for the normalized frozen variance. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid SparseReplay

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m : ℕ} {ρ C c u v : ℝ}

namespace SparseReplay

noncomputable def sparseRate (ρ C : ℝ) (D : ClockTree) (n : ℕ) (S : Finset (ClockNode m)) :=
  let p := S.card / (2:ℝ)^m
  let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
  packetConstant C * p * (1 + log (1/p))^2 * (1 + log A) + log n / (2:ℝ)^m

noncomputable def refineRate (ρ C : ℝ) (D : ClockTree) (n m : ℕ) (v : ℝ) :=
  let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
  (1 + 6*packetConstant C) * (1 + log A + log (ρ^(2/3:ℝ)/v)) + log n / (2:ℝ)^m

theorem normalize_radius {w N H U Z R V q : ℝ}
    (hw : 0 < w) (hN : 0 < N) (hH : N*w = H)
    (hq : 0 ≤ q) (hV : 0 ≤ V) (hu : U/N ≤ R)
    (h : |w*Z| ≤ 56 * (√(w*H*V*U) + 4*(q*w)*U)) :
    |Z|/N ≤ 56 * (√(V*R) + (4*q)*R) := by
  have hh : 0 < H := by rw [← hH]; positivity
  have hU := (div_le_iff₀ hN).mp hu
  have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ w*H*V))
  rw [show w*H*V*(R*N) = H^2*(V*R) by rw [← hH]; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hh.le] at hs
  have ht := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4*(q*w))
  rw [abs_mul,abs_of_pos hw] at h
  apply (div_le_iff₀ hN).mpr
  apply (mul_le_mul_iff_right₀ hw).mp
  have hs' : √(w*H*V*U) ≤ (N*w)*√(V*R) := by rw [hH]; exact hs
  linarith only [h,ht,hs']

end SparseReplay

theorem ClockLaw.sparse_radius (h : ClockLaw X μ) (hn : 2 ≤ n) (hn' : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 0 < log n)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hρ : 1 ≤ ρ) (hr : (log n)^(3/2:ℝ) ≤ ρ)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z → ∀ S : Finset (ClockNode (m+1)), S.Nonempty →
        let D := density K W z n r d
        let a := weights ρ D S
        let w := (width d (m+1):ℝ)
        let b := c * ρ^(2/3:ℝ)
        let R := sparseRate ρ C D n S
        ∀ V : ℝ, 0 ≤ V →
        frozenVariance μ (X 0) n (fun t y => ∑ p ∈ S,
          a p * comparisonIncrement μ (X 0) W z n r d b p t y) ≤ w * (2:ℝ)^d * V →
        |∑ p ∈ S, a p * comparisonTree μ (X 0) W z n r d b (m+1) p| / (2:ℝ)^(m+1) ≤
          56 * (√(V*R) + 16*R) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hc' := le_mul_of_one_le_right (zero_le_one.trans hc)
    (one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3))
  obtain ⟨E,hE,he⟩ := h.sparse_compare_event hn hd (zero_lt_one.trans_le hρ)
    ((zero_lt_one.trans_le hc).trans_le hc')
    (fun x => (hC x).trans (div_le_div_of_nonneg_right hc' (by norm_num))) r
  refine ⟨E,hE,?_⟩
  intro ω hω K W hcharge hocc z hz S hS D a w b R V hV hv
  have hbits := hcharge.sparse hK hc hC hρ hS hm hd hz h₀ hocc
  have hsum := he ω hω z hz S (h.rounded_root hn' hM hL hr hz W) _ hv
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  have heq : (2:ℝ)^(m+1)*w = (2:ℝ)^d := by unfold w; exact_mod_cast width_mul hd.le
  have ht := normalize_radius hw (by positivity) heq (by norm_num : (0:ℝ) ≤ 4) hV hbits hsum
  rw [show (4:ℝ)*4 = 16 by norm_num] at ht
  exact ht

theorem ClockLaw.refine_radius (h : ClockLaw X μ) (hn : 2 ≤ n) (hn' : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 0 < log n)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hρ : 1 ≤ ρ) (hr : (log n)^(3/2:ℝ) ≤ ρ)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C)
    (hv : 1 ≤ v) (hvu : v ≤ u) (hu : u ≤ ρ^(2/3:ℝ)) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z →
        let D := density K W z n r d
        let a := weights ρ D (univ : Finset (ClockNode (m+1)))
        let w := (width d (m+1):ℝ)
        let R := refineRate ρ C D n (m+1) v
        let T := fun b => comparisonIncrement μ (X 0) W z n r d (c*b) (m := m+1)
        let F := fun b => comparisonTree μ (X 0) W z n r d (c*b) (m+1)
        ∀ V : ℝ, 0 ≤ V →
        frozenVariance μ (X 0) n (fun t y => ∑ p,
          a p * (T v p t y - T u p t y)) ≤ w * (2:ℝ)^d * V →
        |∑ p, a p * (F v p - F u p)| / (2:ℝ)^(m+1) ≤ 56 * (√(V*R) + 32*R) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hc' := le_mul_of_one_le_right (zero_le_one.trans hc) hv
  obtain ⟨E,hE,he⟩ := h.sparse_refine_event hn hd (zero_lt_one.trans_le hρ)
    ((zero_lt_one.trans_le hc).trans_le hc')
    (fun x => (hC x).trans (div_le_div_of_nonneg_right hc' (by norm_num)))
    (mul_le_mul_of_nonneg_left hvu (zero_le_one.trans hc)) r
  refine ⟨E,hE,?_⟩
  intro ω hω K W hcharge hocc z hz D a w R T F V hV hvar
  have hbits := hcharge.refine hK hc hC hρ hv hvu hu hm hd hz h₀ hocc
  have hsum := he ω hω z hz univ (h.rounded_root hn' hM hL hr hz W) _ hvar
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  have heq : (2:ℝ)^(m+1)*w = (2:ℝ)^d := by unfold w; exact_mod_cast width_mul hd.le
  have ht := normalize_radius hw (by positivity) heq (by norm_num : (0:ℝ) ≤ 8) hV hbits hsum
  rw [show (4:ℝ)*8 = 32 by norm_num] at ht
  exact ht

end KiwiLean.P5a
