import KiwiLean.P5e.StandardUpper
import KiwiLean.P5d.PositiveRescaling

/-! The strict upper bound passes to every centered planar iid walk
of covariance cI, c>0. This needs only the upper transfer, not the
identification of the limiting exponent or any lower bound. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d Pieces Filter Real Matrix
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD 2} {c : ℝ}

private theorem normalize_walk (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov) :
    ∃ Y : Ω → ℕ → VectorD 2, WalkIID Y (P : Measure Ω) ∧
      BrownianMesh Y (P : Measure Ω) (wiener unitCov) ∧
      expectedWeak P Y = expectedWeak P X ∧ expectedStrict P Y = expectedStrict P X ∧
      (∀ ω n, weakLis n (Y ω) = weakLis n (X ω)) ∧
      (∀ ω n, strictLis n (Y ω) = strictLis n (X ω)) := by
  let u : VectorD 2 := fun _ ↦ √(c⁻¹)
  have hu : ∀ i, 0 < u i := fun _ ↦ Real.sqrt_pos.mpr (inv_pos.mpr hc)
  let Y := fun ω ↦ reweight u ∘ X ω
  have hy : WalkIID Y (P : Measure Ω) := h.reweighted u
  have hv : stepCovariance Y (P : Measure Ω) = unitCov := by
    unfold Y u
    rw [reweight_covariance,he,diagonal_sqrt_mul _ (inv_pos.mpr hc),
      inv_smul_smul₀ hc.ne']
  refine ⟨Y,hy,hy.wiener_mesh PosSemidef.one hv,?_,?_,
    fun ω ↦ reweight_weak hu (X ω),fun ω ↦ reweight_strict hu (X ω)⟩
  · funext n
    unfold expectedWeak countMean
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      congrArg (fun x : ℕ ↦ (x:ℝ)) (reweight_weak hu (X ω) n))
  · funext n
    unfold expectedStrict countMean
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      congrArg (fun x : ℕ ↦ (x:ℝ)) (reweight_strict hu (X ω) n))

theorem isotropic_limsup (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov) :
    limsup (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop < 1/2 ∧
    limsup (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop < 1/2 ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      limsup (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop < 1/2 ∧
      limsup (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop < 1/2 := by
  obtain ⟨Y,hy,hB,hw,hs,hw',hs'⟩ := normalize_walk h hc he
  have hm := hy.expected_upper hB
  rw [hw,hs] at hm
  have hg := standard_planar_gamma_lt_half
  refine ⟨hm.1.trans_lt hg,hm.2.trans_lt hg,?_⟩
  filter_upwards [hy.ae_upper hB] with ω hω
  simp only [hw',hs'] at hω
  exact ⟨hω.1.trans_lt hg,hω.2.trans_lt hg⟩

private theorem score_power {s : ℕ → ℝ} {a : ℝ} (hs : ∀ n : ℕ, 0 < n → 1 ≤ s n)
    (hm : Monotone s) (h : RateUpper (fun m ↦ s (2^m)) (gamma (wiener unitCov)))
    (ha : gamma (wiener unitCov) < a) :
    ∀ᶠ n : ℕ in atTop, s n < (n:ℝ)^a := by
  filter_upwards [all_horizons_upper (gamma_nonneg _) hs hm h a ha,eventually_gt_atTop 1]
    with n hn hn'
  have hp : (1:ℝ) < n := by exact_mod_cast hn'
  have hq := zero_lt_one.trans hp
  apply (Real.log_lt_log_iff (zero_lt_one.trans_le (hs n (by omega))) (by positivity)).mp
  rw [Real.log_rpow hq]
  exact (div_lt_iff₀ (log_pos hp)).mp hn

theorem isotropic_power (h : WalkIID X (P : Measure Ω)) (hc : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • unitCov)
    {a : ℝ} (ha : gamma (wiener unitCov) < a) :
    (∀ᶠ n : ℕ in atTop,
      expectedWeak P X n < (n:ℝ)^a ∧ expectedStrict P X n < (n:ℝ)^a) ∧
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n : ℕ in atTop,
      (weakLis n (X ω):ℝ) < (n:ℝ)^a ∧ (strictLis n (X ω):ℝ) < (n:ℝ)^a := by
  obtain ⟨Y,hy,hB,hw,_,hw',_⟩ := normalize_walk h hc he
  have ht := hy.weak_rate hB
  have hr : RateUpper (fun m ↦ expectedWeak P X (2^m)) (gamma (wiener unitCov)) := by
    rw [← hw]
    exact ht
  have hp (n : ℕ) (hn : 0 < n) : 1 ≤ expectedWeak P X n :=
    one_le_countMean (fun ω ↦ weak_pos hn (X ω)) (h.weak_integrable n)
  have hm : Monotone (expectedWeak P X) :=
    fun i j hij ↦ integral_mono (h.weak_integrable i) (h.weak_integrable j)
      (fun ω ↦ Nat.cast_le.mpr ((weak_wordScore 2).mono hij (X ω)))
  constructor
  · filter_upwards [score_power hp hm hr ha] with n hn
    refine ⟨hn,lt_of_le_of_lt ?_ hn⟩
    exact integral_mono (h.strict_integrable n) (h.weak_integrable n)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak _ _))
  have hz := ae_geometric_upper (Z := fun m ω ↦ weakLis (2^m) (Y ω)) (s := b P Y)
    (fun m ↦ hy.weak_geometric (2^m)) hy.b_ge_one
    (fun _ ω ↦ weak_pos (by positivity) (Y ω)) ht
  filter_upwards [hz] with ω hω
  simp only [hw'] at hω
  have hp' (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ weakLis n (X ω) := by
    exact_mod_cast (show 1 ≤ weakLis n (X ω) from weak_pos hn _)
  have hm' : Monotone (fun n ↦ (weakLis n (X ω):ℝ)) :=
    fun _ _ hij ↦ Nat.cast_le.mpr ((weak_wordScore 2).mono hij (X ω))
  filter_upwards [score_power hp' hm' hω ha] with n hn
  exact ⟨hn,(Nat.cast_le.mpr (strict_le_weak n (X ω))).trans_lt hn⟩

#print axioms isotropic_limsup
#print axioms isotropic_power
end
end KiwiLean.P5e
