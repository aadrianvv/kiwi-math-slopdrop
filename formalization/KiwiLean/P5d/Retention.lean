import KiwiLean.P5d.GapScore
import KiwiLean.P5d.ClusterTail

/-! Local coupling rather than differentiation of a product density.
For a fixed source path, choose one maximizing chain and only count
which individual observations survive. No measurable choice of optimal
chains, or independence of survival events for different times, is used. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

variable {N d L : ℕ} {a D s g : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℕ → VectorD d}

theorem retention_bound (hm : Measurable Y) (g : ℝ)
    (x : ℕ → VectorD d) (z : VectorD d)
    (h : ∀ i < N, 1/2 ≤ μ.real {ω | walk (Y ω) i = z + x i}) :
    (chainLength (GapStep g) N x:ℝ) ≤ 2 * wordMean (gapScore g) Y μ N := by
  obtain ⟨u,hu,hc,he⟩ := chain_attained (GapStep g) N x
  let A (i : ℕ) := {ω | walk (Y ω) i = z + x i}
  have ha (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_eq_fun ((vector_walk_measurable i).comp hm) measurable_const
  let F (i : ℕ) := (A i).indicator (fun _ ↦ (1:ℝ))
  have hi (i : ℕ) (_ : i ∈ u) : Integrable (F i) μ := (integrable_const _).indicator (ha i)
  have hlo : (u.card:ℝ)*(1/2:ℝ) ≤ ∫ ω, ∑ i ∈ u, F i ω ∂μ := by
    rw [integral_finsetSum _ hi]
    have hh := sum_le_sum (s := u) (fun i hi ↦ h i (mem_range.mp (hu hi)))
    rw [sum_const,nsmul_eq_mul] at hh
    refine hh.trans_eq (sum_congr rfl fun i _ ↦ ?_)
    unfold F
    rw [integral_indicator_const _ (ha i),smul_eq_mul,mul_one]
  have hhi : (∫ ω, ∑ i ∈ u, F i ω ∂μ) ≤ wordMean (gapScore g) Y μ N := by
    apply integral_mono (integrable_finsetSum _ hi) ((gap_wordScore g d).integrable hm N)
    intro ω
    change (∑ i ∈ u, F i ω) ≤ (gapScore g N (Y ω):ℝ)
    let v := u.filter (fun i ↦ ω ∈ A i)
    have hv : v ⊆ u := filter_subset _ _
    have hs (i : ℕ) (hi : i ∈ v) : ω ∈ A i := (mem_filter.mp hi).2
    have hh : (∑ i ∈ u, F i ω) = (v.card:ℝ) := by
      calc
        _ = ∑ i ∈ v, F i ω := (sum_subset hv fun i hi hn ↦
          Set.indicator_of_notMem (fun ha ↦ hn (mem_filter.mpr ⟨hi,ha⟩)) _).symm
        _ = ∑ _i ∈ v, (1:ℝ) := sum_congr rfl fun i hi ↦ Set.indicator_of_mem (hs i hi) _
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
    rw [hh]
    apply Nat.cast_le.mpr
    apply le_optimum (P := Chain (GapStep g) (walk (Y ω))) (hv.trans hu)
    intro i hi j hj hij r
    have hi' : walk (Y ω) i = z + x i := hs i hi
    have hj' : walk (Y ω) j = z + x j := hs j hj
    rw [hi',hj',Pi.add_apply,Pi.add_apply]
    linarith only [hc i (hv hi) j (hv hj) hij r]
  rw [← he]
  linarith only [hlo,hhi]

theorem retained_cells (hm : Measurable Y) (f : WalkPath d)
    (ha : 0 ≤ a) (hs : 0 < s) (hd : 0 ≤ D)
    (hg : g ≤ s*(D-2*a*((d:ℝ)+1))-2*a)
    (ho : Occupation N (starts N f) (2*D) L)
    (hf : ∀ i < N, ∀ t ∈ cell N i, dist (starts N f i) (f t) ≤ a)
    (z : VectorD d)
    (h : ∀ i < N, 1/2 ≤ μ.real {ω | walk (Y ω) i = z + shear s (starts N f i)}) :
    (count N f:ℝ) ≤ 2*L*wordMean (gapScore g) Y μ N := by
  have hh := retention_bound hm g (shear s ∘ starts N f) z h
  have hc : (count N f:ℝ) ≤ L*(chainLength (GapStep g) N (shear s ∘ starts N f):ℝ) := by
    exact_mod_cast thin_cell_chain ha hs hd hg ho hf
  linarith only [hc,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg L)]

#print axioms retention_bound
#print axioms retained_cells
end
end KiwiLean.P5d
