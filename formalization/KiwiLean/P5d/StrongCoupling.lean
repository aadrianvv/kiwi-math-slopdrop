import KiwiLean.P5d.FiniteGaussian

/-! A law-level strong-approximation hypothesis and its weaker dyadic
consequence. Neither existence of a coupling nor any exponential
moment theorem is postulated as an axiom. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
noncomputable section

abbrev PairedWords (d : ℕ) := (ℕ → VectorD d) × (ℕ → VectorD d)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d : ℕ} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

def MatchedWords (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (S : Matrix (Fin d) (Fin d) ℝ) (Q : ProbabilityMeasure (PairedWords d)) : Prop :=
  (Q : Measure (PairedWords d)).map Prod.fst = (P : Measure Ω).map X ∧
  (Q : Measure (PairedWords d)).map Prod.snd =
    (streamLaw S : Measure (GaussianStream d)).map streamSteps

/-- The extra input for the quantitative transfer. Even the implied
constant may depend on the pair of paths. -/
def StrongApproximation (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ Q : ProbabilityMeasure (PairedWords d), MatchedWords P X S Q ∧
    ∀ᵐ z ∂(Q : Measure (PairedWords d)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, dist (walk z.1 n) (walk z.2 n) ≤ C * log n

def badPair (d k : ℕ) : Set (PairedWords d) :=
  {z | ∃ i < 2^k, (k:ℝ)^2 < dist (walk z.1 i) (walk z.2 i)}

/-- Couplings may vary with k. A fixed failure budget suffices. -/
def DyadicCoupling (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ Q : ProbabilityMeasure (PairedWords d),
    MatchedWords P X S Q ∧ (Q : Measure (PairedWords d)).real (badPair d k) ≤ 1/8

theorem badPair_measurable (d k : ℕ) : MeasurableSet (badPair d k) := by
  have he : badPair d k = ⋃ i < 2^k, {z : PairedWords d |
      (k:ℝ)^2 < dist (walk z.1 i) (walk z.2 i)} := by ext; simp [badPair]
  rw [he]
  exact MeasurableSet.iUnion (fun i ↦ MeasurableSet.iUnion (fun _ ↦
    measurableSet_lt measurable_const (((vector_walk_measurable i).comp measurable_fst).dist
      ((vector_walk_measurable i).comp measurable_snd))))

private theorem eventually_close {z : PairedWords d} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, dist (walk z.1 n) (walk z.2 n) ≤ C * log n) :
    ∀ᶠ k : ℕ in atTop, z ∉ badPair d k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  let M := ∑ i ∈ range N, dist (walk z.1 i) (walk z.2 i)
  have ht : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C * log 2)),
    ht.eventually (eventually_ge_atTop M)] with k hk hb
  rintro ⟨i,hi,hl⟩
  apply hl.not_ge
  rcases lt_or_ge i N with hin|hin
  · have hh : dist (walk z.1 i) (walk z.2 i) ≤ M :=
      single_le_sum (f := fun j ↦ dist (walk z.1 j) (walk z.2 j))
        (fun _ _ ↦ dist_nonneg) (mem_range.mpr hin)
    exact hh.trans (hb.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero k))
  obtain ⟨he,hp⟩ := hN i hin
  have hh := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < i)
    (show (i:ℝ) ≤ (2:ℝ)^k by exact_mod_cast hi.le)
  rw [log_pow] at hh
  exact he.trans ((mul_le_mul_of_nonneg_left hh hc).trans
    (by linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k)]))

theorem StrongApproximation.dyadic (h : StrongApproximation P X S) : DyadicCoupling P X S := by
  obtain ⟨Q,hQ,hc⟩ := h
  let μ := (Q : Measure (PairedWords d))
  let Z (k : ℕ) := (badPair d k).indicator (fun _ ↦ (1:ℝ))
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun k ↦ Z k z) atTop (𝓝 0) := by
    filter_upwards [hc] with z hz
    obtain ⟨C,hC,h⟩ := hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_close hC h] with k hn
    exact (Set.indicator_of_notMem hn (fun _ ↦ (1:ℝ))).symm
  have hm (k : ℕ) : AEStronglyMeasurable (Z k) μ :=
    ((integrable_const _).indicator (badPair_measurable d k) : Integrable (Z k) μ).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ z ∂μ, ‖Z k z‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ badPair d k <;> simp [Z,hz]
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (F := Z) (f := fun _ ↦ (0:ℝ))
    (fun _ ↦ (1:ℝ)) hm (integrable_const _) hb hlim
  rw [integral_zero] at hi
  filter_upwards [hi.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)] with k hk
  unfold Z at hk
  rw [integral_indicator_const _ (badPair_measurable d k),smul_eq_mul,mul_one] at hk
  exact ⟨Q,hQ,hk.le⟩

#print axioms StrongApproximation.dyadic
end
end KiwiLean.P5d
