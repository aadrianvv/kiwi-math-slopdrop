import KiwiLean.R033.InitialMarkLimits

/-! A finite-observation route to uniqueness. If each bounded initial
observable can be replaced by another finite observable with a uniformly
smaller range, the error need only be small relative to the range removed.
Neither the new cutoff nor the start time has to be uniform. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem finite_test_convergence {ι : Type} (p : ι → ℕ → ℝ)
    (bounds : ∀ i, ∀ᶠ n in atTop, p i n ∈ Icc 0 1)
    (step : ∀ δ : ℝ, 0 < δ → ∃ c ∈ Ioc (0:ℝ) 1, ∀ i, ∃ (j : ι) (a : ℝ),
      ∀ᶠ n in atTop, |p i n - (a + (1-c)*p j n)| ≤ c*δ) (i : ι) :
    ∃ b : ℝ, Tendsto (p i) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  let δ := ε/4
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨c,⟨cp,c1⟩,reduce⟩ := step δ dp
  have rp : 0 ≤ 1-c := sub_nonneg.mpr c1
  have contract (k : ℕ) (u : ι) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |p u m - p u n| ≤ (1-c)^k + 2*δ := by
    induction k generalizing u with
    | zero =>
      obtain ⟨N,hN⟩ := eventually_atTop.1 (bounds u)
      refine ⟨N,?_⟩
      intro m hm n hn
      rw [pow_zero,abs_le]
      obtain ⟨a,b⟩ := hN m hm
      obtain ⟨d,e⟩ := hN n hn
      constructor <;> linarith
    | succ k ih =>
      obtain ⟨v,a,h⟩ := reduce u
      obtain ⟨N,hN⟩ := eventually_atTop.1 h
      obtain ⟨M,hM⟩ := ih v
      refine ⟨max N M,?_⟩
      intro m hm n hn
      obtain ⟨x,y⟩ := abs_le.mp (hN m (le_of_max_le_left hm))
      obtain ⟨z,w⟩ := abs_le.mp (hN n (le_of_max_le_left hn))
      have t := mul_le_mul_of_nonneg_left
        (hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)) rp
      rw [←abs_of_nonneg rp,←abs_mul,abs_le,abs_of_nonneg rp] at t
      rw [abs_le,pow_succ]
      constructor <;> linarith only [x,y,z,w,t.1,t.2]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one rp (by linarith : 1-c < 1)).eventually_lt_const dp).exists
  obtain ⟨N,hN⟩ := contract k i
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  exact (hN m hm n hn).trans_lt (by unfold δ at *; linarith)

#print axioms finite_test_convergence
end KiwiLean.R033
