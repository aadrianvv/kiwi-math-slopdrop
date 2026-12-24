import KiwiLean.P5e.ConeCoordinate
import KiwiLean.P5e.ConeOrder

/-! Strict covering exponents for every fixed pointed solid convex
cone and every positive definite Wiener covariance. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory KiwiLean.P5d Visits Pieces Real Filter Metric
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {K : Set (VectorD d)}

theorem projection (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) :
    ∃ (A : VectorD d →L[ℝ] Plane) (m : ℕ), Dominates A K m ∧
      (wiener S : Measure (WalkPath d)).map (endpoint A) = planar 1 := by
  obtain ⟨U,V,hu,h⟩ := coordinate hd hs hk hi
  obtain ⟨c,hc,he⟩ := hk.coercive hu
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (‖V‖/c) (by norm_num : (1:ℝ) < 2)
  refine ⟨U.prod V,m,?_,h⟩
  intro x hx
  change |V x| ≤ U x * 2^m
  rw [← Real.norm_eq_abs]
  exact (V.le_opNorm x).trans ((mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hm).le
    (norm_nonneg x)).trans ((show (2:ℝ)^m*c*‖x‖ = c*‖x‖*2^m by ring).trans_le
      (mul_le_mul_of_nonneg_right (he x hx) (by positivity))))

theorem cone_cells (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) :
    ∃ R : ℕ, 1 < R ∧ (∃ d : ℕ, R = 2^d) ∧ ∃ c < log (R:ℝ),
      ∀ᵐ w ∂(wiener S : Measure (WalkPath d)),
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
        ∀ E : Set ↥unitInterval, Ordered K w E →
          ((timeCells (R^n) (Subtype.val '' E)).card:ℝ) ≤ L * exp (c*n) := by
  obtain ⟨A,m,hm,hA⟩ := projection hd hs hk hi
  exact ordered_cells (wiener_spec S) hA hm

theorem cone_cover (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ᵐ w ∂(wiener S : Measure (WalkPath d)),
      ∀ E : Set ↥unitInterval, Ordered K w E →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
        (coveringNumber ε (Subtype.val '' E : Set ℝ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) := by
  obtain ⟨A,m,hm,hA⟩ := projection hd hs hk hi
  exact ordered_cover (wiener_spec S) hA hm

#print axioms projection
#print axioms cone_cells
#print axioms cone_cover
end
end KiwiLean.P5e.Squash