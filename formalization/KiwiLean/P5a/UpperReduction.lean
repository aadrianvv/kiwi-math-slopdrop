module

public import KiwiLean.P5a.SimpleScale
public import KiwiLean.P5a.Occupation

/-!
# Reduction to a single deterministic root

At time 4^N it suffices to control the centered root of width 2^(N+k+1)
for one fixed k. We intersect three events of positive joint probability:
a lower bound on the realized LIS relative to its mean, containment of
the walk in the root, and the proposed occupation estimate. This avoids
integrating a random choice of root or controlling all translates.
-/

@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory ProbabilityTheory Filter Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

structure CenteredWalk (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop extends IID X μ where
  square : MemLp (X 0) 2 μ
  centered : (∫ ω, X 0 ω ∂μ) = 0
  variance : 0 < ∫ ω, X 0 ω ^ 2 ∂μ

structure ClockLaw (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop extends CenteredWalk X μ where
  near : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ clock μ (X 0) x

theorem CenteredWalk.normalize (h : CenteredWalk X μ) :
    ∃ c : ℝ, 0 < c ∧ ClockLaw (fun i ω => c * X i ω) μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨c,hc,hs,hz,hv,hk⟩ := exists_clock_scale h.square h.centered h.variance
  have hm : Measurable (fun x : ℝ => c*x) := measurable_const.mul measurable_id
  exact ⟨c,hc,⟨⟨⟨fun i => hm.comp (h.meas i),
    h.indep.comp (fun _ x => c*x) (fun _ => hm), fun i j => (h.law i j).comp hm⟩,
    hs,hz,hv⟩,hk⟩⟩

theorem lis_scale_pos {c : ℝ} (hc : 0 < c) (x : ℕ → ℝ) (n : ℕ) :
    lis n (fun i => c * x i) = lis n x := by
  have hm (s : Set ℕ) :
      MonotoneOn (walk (fun i => c * x i)) s ↔ MonotoneOn (walk x) s := by
    simp only [MonotoneOn,walk,← mul_sum,mul_le_mul_iff_right₀ hc]
  simp only [lis, hm]

theorem meanLis_scale_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    meanLis (fun i ω => c * X i ω) μ n = meanLis X μ n := by
  unfold meanLis
  exact integral_congr_ae (ae_of_all _ fun ω => congrArg Nat.cast
    (lis_scale_pos hc (sample X ω) n))

theorem IID.mean_le_of_two_events (h : IID X μ) {A B : Set Ω} {n : ℕ}
    (hn : 0 < n) (ha : μ.real A ≤ 1 / 8) (hb : μ.real B ≤ 1 / 8) {M : ℝ}
    (hgood : ∀ ω ∉ A, ω ∉ B → (lis n (sample X ω) : ℝ) ≤ M) :
    meanLis X μ n ≤ 8 * M := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let C := {ω | meanLis X μ n > 8 * (lis n (sample X ω) : ℝ)}
  have hc : μ.real C ≤ 1/2 := by simpa [C] using h.mean_lower_tail (j := 1) le_rfl hn
  by_contra! hbad
  have hsub : Set.univ ⊆ (A ∪ B) ∪ C := by
    intro ω _
    by_cases hw : ω ∈ A ∪ B
    · exact Or.inl hw
    exact Or.inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hgood ω (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h))) (by norm_num : (0:ℝ) ≤ 8)) hbad)
  have he := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ha hb)) hc))
  rw [probReal_univ] at he
  norm_num at he

/-- Only one prescribed spatial interval per time horizon is needed.
The second exceptional set can be chosen without a measurability proof
for the supremum defining occupation. -/
theorem ClockLaw.mean_le_of_root (h : ClockLaw X μ) (k n : ℕ) (hn : 0 < n)
    {A B : Set Ω} (ha : μ.real A ≤ 1 / 8) (hb : μ.real B ≤ 1 / 8)
    (hr : ∀ ω ∉ A, ∀ t < n, |walk (sample X ω) t| ≤ (2:ℝ)^k)
    {M : ℝ} (hu : ∀ ω ∉ B, occupation (clock μ (X 0)) (walk (sample X ω)) n
      (-(2^k : ℤ)) (2^(k+1)) ≤ M) :
    meanLis X μ n ≤ 8 * M := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  apply h.toIID.mean_le_of_two_events hn ha hb
  intro ω hω hω'
  refine le_trans (lis_le_occupation
    (clock_nonneg (h.square.integrable (by norm_num)) h.centered) h.near (by positivity)
    ?_) (hu ω hω')
  intro t ht
  have he := abs_le.mp (hr ω hω t ht)
  push_cast
  rw [pow_succ]
  constructor <;> linarith only [he.1,he.2]

/-- For each fixed padding k there is just one horizon and one
spatial interval at every scale. -/
def FixedRootEstimate (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ B : Set Ω, μ.real B ≤ 1 / 8 ∧
    ∀ ω ∉ B, occupation (clock μ (X 0)) (walk (sample X ω)) ((2^N)^2)
      (-(2^(N+k) : ℤ)) (2^(N+k+1)) ≤ C * (2:ℝ)^N * (log ((2:ℝ)^N)) ^ (3/2:ℝ)

/-- The only range input is a uniform probability bound at one fixed
multiple of the square-root scale. -/
theorem ClockLaw.upper_of_root (h : ClockLaw X μ) (hr : FixedRootEstimate X μ)
    (ht : ∃ k : ℕ, ∀ N : ℕ, ∃ A : Set Ω, μ.real A ≤ 1 / 8 ∧
      ∀ ω ∉ A, ∀ t < (2^N)^2, |walk (sample X ω) t| ≤ (2:ℝ)^(N+k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C * target n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨k,hk⟩ := ht
  obtain ⟨C,hC,hu⟩ := hr k
  refine h.toIID.upper_of_dyadic (C := 8*C) (by positivity) (L := 1) (by decide) ?_
  filter_upwards [hu] with N hN
  obtain ⟨B,hb,hb'⟩ := hN
  obtain ⟨A,ha,ha'⟩ := hk N
  rw [one_mul,mul_assoc (8:ℝ) C,mul_assoc (8:ℝ)]
  exact h.mean_le_of_root _ _ (by positivity) ha hb ha' hb'

end KiwiLean.P5a
