import KiwiLean.P4b.DyadicVersion
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed

/-! Countable concentration estimate for a dyadic guard. -/
namespace KiwiLean.P4b.Dyadic
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {b c D : ℝ} {q : ℕ}

def Bound (X : ℝ → Ω → ℝ) (P : Measure Ω) (b : ℝ) (q : ℕ) (D : ℝ) : Prop :=
  ∀ (n : ℕ) (k : ℤ) (c : ℝ), 0 < c →
    P.real {ω | c*b^n < |X (point n (k+1)) ω - X (point n k) ω|} ≤ D * (b^n / c)^q

private lemma union_bound [IsFiniteMeasure P] {S : ℕ → Set Ω} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hD : 0 ≤ D)
    (hs : ∀ n, P.real (S n) ≤ D*r^n) :
    P.real (⋃ n, S n) ≤ D / (1-r) := by
  have hh : Summable (fun n ↦ D*r^n) := (summable_geometric_of_lt_one hr hr').mul_left _
  have he : D / (1-r) = ∑' n : ℕ, D*r^n := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr', div_eq_mul_inv]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hD (sub_nonneg.mpr hr'.le)) ?_
  rw [he,ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hh]
  refine (measure_iUnion_le S).trans (ENNReal.tsum_le_tsum fun i ↦ ?_)
  exact (ofReal_measureReal (measure_ne_top P (S i))).symm.trans_le (ENNReal.ofReal_le_ofReal (hs i))

theorem Bound.tail [IsFiniteMeasure P] (h : Bound X P b q D)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hs : 2*b^q < 1) (K : ℕ) (hc : 0 < c) :
    P.real {ω | ¬Guard K b c (fun x ↦ X x ω)} ≤
      ((2*K+1)*D / (1-2*b^q)) / c^q := by
  let S := fun n k ↦ {ω | c*b^n < |X (point n (k+1)) ω - X (point n k) ω|}
  have hi : {ω | ¬Guard K b c (fun x ↦ X x ω)} ⊆ ⋃ n, ⋃ k ∈ zone K n, S n k := by
    intro ω hω
    simp only [mem_ofPred,Guard] at hω
    push Not at hω
    obtain ⟨n,k,hk,hw⟩ := hω
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨k,hk,hw⟩⟩
  refine (measureReal_mono hi).trans ?_
  rw [div_right_comm]
  apply union_bound (by positivity) hs (by positivity)
  intro n
  refine (measureReal_biUnion_finset_le (zone K n) (S n)).trans ?_
  calc
    _ ≤ ∑ _k ∈ zone K n, D * (b^n / c)^q := Finset.sum_le_sum fun k _ ↦ h n k c hc
    _ = ((zone K n).card:ℝ) * (D * (b^n / c)^q) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((2*K+1:ℝ)*2^n) * (D * (b^n / c)^q) :=
      mul_le_mul_of_nonneg_right (zone_card K n) (by positivity)
    _ = _ := by rw [div_pow,mul_pow,← pow_mul,Nat.mul_comm n,pow_mul]; ring

theorem Bound.ae [IsFiniteMeasure P] (h : Bound X P b q D)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hq : 0 < q) (hs : 2*b^q < 1) :
    ∀ᵐ ω ∂P, ω ∈ controlled X b := by
  unfold controlled
  simp only [mem_ofPred,ae_all_iff]
  intro K
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  have hl := tendsto_const_nhds (x := (2*K+1)*D / (1-2*b^q))
    |>.div_atTop ((tendsto_pow_atTop hq.ne').comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  refine le_trans (measureReal_mono ?_) (h.tail hb hD hs K (c := d) (by positivity))
  exact fun ω hω hg ↦ hω ⟨d,hg⟩

#print axioms Bound.ae
end
end KiwiLean.P4b.Dyadic
