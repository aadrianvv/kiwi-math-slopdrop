import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
/-! # A bounded second-moment envelope for any count with geometric tail
No measurability of a count defined by counting geometric components must be
assumed: measurable supersets of the finite tail events suffice. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory Finset
open scoped BigOperators Classical
private theorem odd_sum_real (n:ℕ):(∑k ∈ range n, (2*(k:ℝ)+1))=(n:ℝ)^2:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>rw [sum_range_succ,ih];push_cast;ring
private theorem weighted_quarter (k:ℕ):(2*(k:ℝ)+1)*(1/4:ℝ)^(k+1)≤(1/2:ℝ)^k:=by
  have aux:(k:ℝ)+1≤(2:ℝ)^k:=by
    induction k with
    | zero=>norm_num
    | succ k ih=>rw [pow_succ];push_cast;linarith only [ih,Nat.cast_nonneg (α:=ℝ) k]
  have dom:2*(k:ℝ)+1≤4*(2:ℝ)^k:=by linarith only [aux,Nat.cast_nonneg (α:=ℝ) k]
  calc (2*(k:ℝ)+1)*(1/4:ℝ)^(k+1) ≤ (4*(2:ℝ)^k)*(1/4:ℝ)^(k+1) :=mul_le_mul_of_nonneg_right dom (by positivity)
       _ = (2:ℝ)^k * (1/4:ℝ)^k := by rw [pow_succ];ring
       _ = (1/2:ℝ)^k := by rw [←mul_pow];norm_num
theorem geometric_square_majorant {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (N:Ω→ℕ) (M:ℕ) (size:∀w,N w≤M)
    (tail:∀k:ℕ,μ.real {w|k≤N w}≤(1/4:ℝ)^k) :
    ∃g:Ω→ℝ,Integrable g μ ∧ (∫w,g w ∂μ)≤2 ∧ ∀w,(N w:ℝ)^2≤g w:=by
  let G:=fun k:ℕ=>toMeasurable μ {w|k+1≤N w}
  let f:=fun (k:ℕ) (w:Ω)=>(2*(k:ℝ)+1)*(G k).indicator (fun _=>1) w
  have integ (k:ℕ): Integrable (f k) μ:=
    (((integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable μ _)).const_mul _)
  have pay (k:ℕ):(∫ w,f k w ∂μ)≤(1/2:ℝ)^k:=by
    unfold f
    have charge:(∫ w,(G k).indicator (fun _=>(1:ℝ)) w ∂μ)=μ.real (G k):=integral_indicator_one (measurableSet_toMeasurable μ _)
    rw [integral_const_mul,charge]
    apply le_trans _ (weighted_quarter k)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [G,Measure.real,measure_toMeasurable] using tail (k+1)
  have pos (k:ℕ) (w:Ω):0≤f k w:=by
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _=>zero_le_one) w)
  refine ⟨fun w=>∑k ∈ range M,f k w,integrable_finsetSum _ (fun k _=>integ k),?_,?_⟩
  · rw [integral_finsetSum _ (fun k _=>integ k)]
    exact (sum_le_sum (fun k (_:k∈range M)=>pay k)).trans (sum_geometric_two_le M)
  intro w
  calc (N w:ℝ)^2 = ∑k ∈ range (N w), (2*(k:ℝ)+1) := (odd_sum_real _).symm
       _ = ∑k ∈ range (N w), f k w := by
         apply sum_congr rfl
         intro k hk
         have m:w∈G k:=subset_toMeasurable μ _ (show k+1≤N w from mem_range.mp hk)
         simp only [f,Set.indicator_of_mem m,mul_one]
       _ ≤ ∑k ∈ range M,f k w:=sum_le_sum_of_subset_of_nonneg (range_mono (size w)) (fun k _ _=>pos k w)
#print axioms geometric_square_majorant
end KiwiLean.R404.RingTransfer
