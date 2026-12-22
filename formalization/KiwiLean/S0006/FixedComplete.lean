import KiwiLean.S0006.DimensionEndpoint
import KiwiLean.S0006.ShallowDetection
import KiwiLean.S0006.FixedDistance
import KiwiLean.S0006.FixedLipschitz

/-! The fixed-dimensional companion to S0006: in dimensions n≥5 the
relative-distance loss is linear in s while the plane-failure probability is
O(s^((n-2)/2)). The proof works in the standard Euclidean space and uses the
exact iid volume law. The lower bound is stated in extended volume so it also
covers arbitrary convex competitors of infinite volume. -/
namespace KiwiLean.S0006
open scoped ENNReal symmDiff
open Set MeasureTheory MeasureTheory.Measure Metric WithLp

lemma shallow_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (e : E) : StarConvex ℝ (0:E) (shallowBody s e) := by
  intro x hx a b ha hb hab
  rw [smul_zero,zero_add]
  obtain ⟨hz,hr⟩ := hx
  change |axial e (b • x)| ≤ 1 ∧ ‖transverse e (b • x)‖^2 - ‖transverse e (b • x)‖ - s*(axial e (b • x))^2 ≤ 0
  simp only [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
  constructor
  · have := mul_le_mul_of_nonneg_left hz hb
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left hr (sq_nonneg b)
    have h₂ := mul_nonneg (mul_nonneg hb (show 0≤1-b by linarith)) (norm_nonneg (transverse e x))
    nlinarith

theorem fixed_euclidean_counterexample (n : ℕ) (hn : 5 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/4 →
      ∃ (e : EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n))),
        ‖e‖ = 1 ∧ T = shallowBody s e ∧ IsCompact T ∧
        (closedBall 0 1 ⊆ T ∧ T ⊆ closedBall 0 2) ∧
        (0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) T ∧ volume T < ⊤) ∧
        (∀ x, x ∈ T ↔ -x ∈ T) ∧ StarConvex ℝ (0:EuclideanSpace ℝ (Fin n)) T ∧
        (⨍ x in T, x) = 0 ∧
        (∃ r : sphere (0:EuclideanSpace ℝ (Fin n)) 1 → ℝ, Continuous r ∧ LipschitzWith 8 r ∧
          (∀ u, 0 < r u) ∧ ∀ (u : sphere (0:EuclideanSpace ℝ (Fin n)) 1) (t : ℝ),
            0 ≤ t → (t • (u : EuclideanSpace ℝ (Fin n)) ∈ T ↔ t ≤ r u)) ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ D →
          ENNReal.ofReal (c*s*volume.real T) ≤ volume (T ∆ D)) ∧
        IsProbabilityMeasure (uniformIn T) ∧
        (uniformIn T).prod (uniformIn T) (centralFailureFor T) ≤
          ENNReal.ofReal (C * s^(((n-2:ℕ):ℝ)/2)) := by
  let c : ℝ := 1/(192*2^(n-1))
  let C : ℝ := (2:ℝ)^(3*n)*(Real.sqrt 2)^(n-2)
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,?_⟩
  intro s hs hs'
  have hn' : 1 ≤ n := by omega
  have hdim := dimension_ambient n hn'
  have hd : 1 ≤ Module.finrank ℝ (TransverseSpace n) := by rw [dimension_transverse]; omega
  let J : AmbientSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (AmbientSpace n)).reindex (finCongr hdim)).repr
  let v := axis (TransverseSpace n)
  have hv : ‖v‖ = 1 := axis_unit
  let e := J v
  have he : ‖e‖ = 1 := (J.norm_map v).trans hv
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e,0,by intro h; rw [h,norm_zero] at he; norm_num at he⟩⟩
  let T := shallowBody s e
  have hc := shallow_compact hs' e he
  have h₁ := shallow_ball_subset hs.le e he
  have h₂ := shallow_subset_outer hs' e he
  have hpos : 0 < volume T := (ball_mass_pos (E:=EuclideanSpace ℝ (Fin n)) 1 zero_lt_one).trans_le (measure_mono h₁)
  have hfin : volume T < ⊤ := hc.measure_lt_top
  refine ⟨e,T,he,rfl,hc,⟨h₁,h₂⟩,⟨hpos,hfin⟩,shallow_symmetric s e,shallow_star s e,
    shallow_centroid s e,⟨shallowRadius s e,shallow_radius_continuous s e he,shallow_radius_lipschitz hs.le hs' e he,
      shallow_radius_pos s e he,shallow_radial hs.le e he⟩,?_,?_,?_⟩
  · intro D hD
    apply transport_shallow_distance s (c*s) J v _ hD
    intro D' hD'
    have hh := ambient_shallow_distance hs hs' hd hD'
    simpa [c,dimension_transverse] using hh
  · constructor
    simp [uniformIn,ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  · have hh := shallow_failure_probability hs hs' e he
    rw [finrank_euclideanSpace_fin] at hh
    have hpow : (Real.sqrt (2*s))^(n-2) = (Real.sqrt 2)^(n-2)*s^(((n-2:ℕ):ℝ)/2) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_pow]
      congr 1
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [hpow,← mul_assoc] at hh
    exact hh

end KiwiLean.S0006
#print axioms KiwiLean.S0006.fixed_euclidean_counterexample
