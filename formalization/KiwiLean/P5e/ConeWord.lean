import KiwiLean.P5d.WalkComparison
import KiwiLean.P5d.ExponentUpper
import KiwiLean.P5d.RateLower

/-! Scores for cone-ordered subsequences. The increments are tested in
the original coordinates, not through an order of a chosen projection.
The word estimates apply to any measurable set of allowed differences. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory Finset Filter Real KiwiLean.P5d
noncomputable section

variable {d n : ℕ} {K L : Set (VectorD d)}

def Step (K : Set (VectorD d)) (x y : VectorD d) := y - x ∈ K

/-- Use K for weak order, its interior for strict order. -/
def lis (K : Set (VectorD d)) (n : ℕ) (x : ℕ → VectorD d) :=
  chainLength (Step K) n (walk x)

theorem score (hK : MeasurableSet K) : WordScore (lis K) := by
  apply walk_score (Step K)
  · intro z x y h
    simpa only [Step,add_sub_add_left_eq_sub] using h
  intro i j
  exact hK.preimage ((vector_walk_measurable j).sub (vector_walk_measurable i))

theorem lis_pos (K : Set (VectorD d)) (hn : 0 < n) (x : ℕ → VectorD d) :
    0 < lis K n x := by
  have hs : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hc : Chain (Step K) (walk x) {0} := by simp [Chain]
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hc)

theorem lis_mono (h : K ⊆ L) (n : ℕ) (x : ℕ → VectorD d) :
    lis K n x ≤ lis L n x := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained (Step K) n (walk x)
  have ht : Chain (Step L) (walk x) s := fun i hi j hj hij ↦ h (hc i hi j hj hij)
  exact he.symm.trans_le (le_optimum hs ht)

theorem shift_le (K : Set (VectorD d)) (k m : ℕ) (x : ℕ → VectorD d) :
    lis K m (shiftWord k x) ≤ lis K (k+m) x := by
  apply chain_shift_le (Step K)
  intro z u v h
  simpa only [Step,add_sub_add_left_eq_sub] using h

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {γ : ℝ}

def meanLis (K : Set (VectorD d)) (P : ProbabilityMeasure Ω)
    (X : Ω → ℕ → VectorD d) (n : ℕ) := wordMean (lis K) X (P : Measure Ω) n

theorem mean_ge_one (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (n : ℕ) (hn : 0 < n) : 1 ≤ meanLis K P X n :=
  (score hk).mean_pos h.measurable (lis_pos K hn)

theorem mean_mono (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K) :
    Monotone (meanLis K P X) :=
  (score hk).mean_mono h.measurable

theorem mean_le (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hl : MeasurableSet L) (he : K ⊆ L) (n : ℕ) :
    meanLis K P X n ≤ meanLis L P X n :=
  integral_mono ((score hk).integrable h.measurable n) ((score hl).integrable h.measurable n)
    (fun ω ↦ Nat.cast_le.mpr (lis_mono he n (X ω)))

theorem lower_blocks (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (P : Measure Ω).real {ω | (lis K (j*m) (X ω):ℝ) < meanLis K P X m/2} ≤ (3/4:ℝ)^j :=
  (score hk).lower_blocks h.word (shift_le K) (mean_ge_one h hk m hm) j

theorem geometric (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K) (n : ℕ) :
    Geometric (P : Measure Ω) (fun ω ↦ lis K n (X ω)) (tailWidth (meanLis K P X n)) :=
  ((score hk).restart (h.word n)).geometric

theorem ae_upper (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hr : RateUpper (fun m ↦ meanLis K P X (2^m)) γ) :
    ∀ᵐ ω ∂(P : Measure Ω), RateUpper (fun m ↦ (lis K (2^m) (X ω):ℝ)) γ :=
  ae_geometric_upper (Z := fun m ω ↦ lis K (2^m) (X ω))
    (fun m ↦ geometric h hk (2^m)) (fun _ ↦ mean_ge_one h hk _ (by positivity))
    (fun _ ω ↦ lis_pos K (by positivity) (X ω)) hr

theorem ae_lower (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hr : RateLower (fun m ↦ meanLis K P X (2^m)) γ) :
    ∀ᵐ ω ∂(P : Measure Ω), RateLower (fun m ↦ (lis K (2^m) (X ω):ℝ)) γ := by
  have he := (score hk).ae_comparison h.word (fun _ hn ↦ lis_pos K hn) (shift_le K)
  filter_upwards [he] with ω hω
  apply hr.polynomial (fun _ ↦ mean_ge_one h hk _ (by positivity))
    (fun m ↦ by exact_mod_cast (show 1 ≤ lis K (2^m) (X ω) from lis_pos K (by positivity) _))
  filter_upwards [hω,eventually_gt_atTop 0] with m hm hmp
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hmp
  have hc : (⌈6 * log (m:ℝ)⌉₊:ℝ) < 6*log (m:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg h₁))
  exact hm.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hc,h₁,log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)] :
      8*(⌈6 * log (m:ℝ)⌉₊:ℝ) ≤ 56*(m:ℝ)) (Nat.cast_nonneg _))

#print axioms lower_blocks
#print axioms ae_upper
#print axioms ae_lower
end
end KiwiLean.P5e.KOrder