import KiwiLean.R404.Dec24ShapeDiagonalNull
import Mathlib.Topology.Algebra.Support

/-! K1613, §3: explicit compactly supported joint cutoffs for the
nonatomicity argument. They equal one on the diagonal in a target
axial disk, stay between zero and one on the fixed enlarged disk
squared, and vanish eventually at every off-diagonal pair. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

def shapeBallBump (k : ℕ) (x : ℝ×ℝ) : ℝ := max 0 (min 1 ((k:ℝ)+1-dist x 0))

theorem continuous_shapeBallBump (k : ℕ) : Continuous (shapeBallBump k) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_id.dist continuous_const)))

theorem shapeBallBump_range (k : ℕ) (x : ℝ×ℝ) : 0≤shapeBallBump k x ∧ shapeBallBump k x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem shapeBallBump_eq_one {k : ℕ} {x : ℝ×ℝ} (h : x∈closedBall 0 (k:ℝ)) : shapeBallBump k x=1 := by
  have hd : dist x 0≤(k:ℝ) := h
  unfold shapeBallBump
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem shapeBallBump_eq_zero {k : ℕ} {x : ℝ×ℝ} (h : x∉closedBall 0 ((k:ℝ)+1)) : shapeBallBump k x=0 := by
  have hd : (k:ℝ)+1<dist x 0 := lt_of_not_ge h
  unfold shapeBallBump
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hd.le))]

def shapePairBump (j : ℕ) (z : (ℝ×ℝ)×(ℝ×ℝ)) : ℝ := max 0 (1-((j:ℝ)+1)*dist z.1 z.2)

theorem continuous_shapePairBump (j : ℕ) : Continuous (shapePairBump j) :=
  continuous_const.max (continuous_const.sub ((continuous_fst.dist continuous_snd).const_mul ((j:ℝ)+1)))

theorem shapePairBump_range (j : ℕ) (z : (ℝ×ℝ)×(ℝ×ℝ)) : 0≤shapePairBump j z ∧ shapePairBump j z≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) dist_nonneg))⟩

def shapeDiagonalCutoff (k j : ℕ) : BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => shapeBallBump k z.1*shapeBallBump k z.2*shapePairBump j z)
    ((((continuous_shapeBallBump k).comp continuous_fst).mul ((continuous_shapeBallBump k).comp continuous_snd)).mul
      (continuous_shapePairBump j)) 1
    (fun z => by
      have a := shapeBallBump_range k z.1
      have b := shapeBallBump_range k z.2
      have c := shapePairBump_range j z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg a.1 b.1) c.1)]
      exact (mul_le_mul (mul_le_mul a.2 b.2 b.1 zero_le_one) c.2 c.1 (by positivity)).trans_eq (by norm_num))

theorem shapeDiagonalCutoff_range (k j : ℕ) (z : (ℝ×ℝ)×(ℝ×ℝ)) :
    0≤shapeDiagonalCutoff k j z ∧ shapeDiagonalCutoff k j z≤1 := by
  change 0≤shapeBallBump k z.1*shapeBallBump k z.2*shapePairBump j z ∧ _
  have a := shapeBallBump_range k z.1
  have b := shapeBallBump_range k z.2
  have c := shapePairBump_range j z
  exact ⟨mul_nonneg (mul_nonneg a.1 b.1) c.1,
    (mul_le_mul (mul_le_mul a.2 b.2 b.1 zero_le_one) c.2 c.1 (by positivity)).trans_eq (by norm_num)⟩

theorem shapeDiagonalCutoff_eq_one {k j : ℕ} {z : (ℝ×ℝ)×(ℝ×ℝ)} (hz : z∈shapeDiagonal k) :
    shapeDiagonalCutoff k j z=1 := by
  change shapeBallBump k z.1*shapeBallBump k z.2*shapePairBump j z=1
  have hz₂ : z.2∈closedBall 0 (k:ℝ) := hz.1 ▸ hz.2
  rw [shapeBallBump_eq_one hz.2,shapeBallBump_eq_one hz₂]
  unfold shapePairBump
  simp [hz.1]

theorem shapeDiagonalCutoff_support_subset (k j : ℕ) :
    Function.support (shapeDiagonalCutoff k j)⊆(closedBall (0:ℝ×ℝ) ((k:ℝ)+1))×ˢ(closedBall 0 ((k:ℝ)+1)) := by
  intro z hz
  change shapeDiagonalCutoff k j z≠0 at hz
  change z.1∈closedBall (0:ℝ×ℝ) ((k:ℝ)+1) ∧ z.2∈closedBall (0:ℝ×ℝ) ((k:ℝ)+1)
  constructor
  · by_contra ht
    apply hz
    change shapeBallBump k z.1*shapeBallBump k z.2*shapePairBump j z=0
    rw [shapeBallBump_eq_zero ht,zero_mul,zero_mul]
  · by_contra ht
    apply hz
    change shapeBallBump k z.1*shapeBallBump k z.2*shapePairBump j z=0
    rw [shapeBallBump_eq_zero ht,mul_zero,zero_mul]

theorem shapeDiagonalCutoff_compact (k j : ℕ) : HasCompactSupport (shapeDiagonalCutoff k j : (ℝ×ℝ)×(ℝ×ℝ)→ℝ) :=
  HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall (0:ℝ×ℝ) ((k:ℝ)+1)).prod
    (isCompact_closedBall (0:ℝ×ℝ) ((k:ℝ)+1))) (shapeDiagonalCutoff_support_subset k j)

theorem shapeDiagonalCutoff_offdiag {z : (ℝ×ℝ)×(ℝ×ℝ)} (hz : z.1≠z.2) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, shapeDiagonalCutoff k j z=0 := by
  have dp : 0<dist z.1 z.2 := dist_pos.mpr hz
  have H := (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const dp
  filter_upwards [H.eventually_ge_atTop (1:ℝ)] with j hj
  change shapeBallBump k z.1*shapeBallBump k z.2*max 0 (1-((j:ℝ)+1)*dist z.1 z.2)=0
  rw [max_eq_left (sub_nonpos.mpr hj),mul_zero]

/-- The diagonal cutoffs vanish Lebesgue-almost everywhere under the
product of nonatomic σ-finite spatial measures. -/
theorem shapeDiagonalCutoff_ae_tendsto_zero (μ : Measure (ℝ×ℝ)) [NullSingletonClass μ] [SFinite μ]
    (k : ℕ) : ∀ᵐ z ∂(μ.prod μ), Tendsto (fun j => shapeDiagonalCutoff k j z) atTop (𝓝 0) := by
  have diag : (μ.prod μ) (Set.diagonal (ℝ×ℝ))=0 := by
    apply Measure.measure_prod_null_of_ae_null measurableSet_diagonal
    filter_upwards with x
    have E : Prod.mk x ⁻¹' Set.diagonal (ℝ×ℝ)={x} := by ext y; simp [Set.diagonal,eq_comm]
    rw [E]
    exact measure_singleton x
  have ae : ∀ᵐ z ∂(μ.prod μ), z.1≠z.2 := by
    rw [ae_iff]
    simpa only [Set.diagonal,not_not] using diag
  filter_upwards [ae] with z hz
  exact tendsto_const_nhds.congr' ((shapeDiagonalCutoff_offdiag hz k).mono (fun j h => h.symm))

#print axioms shapeDiagonalCutoff_compact
#print axioms shapeDiagonalCutoff_offdiag
end KiwiLean.R404.Triangular
end
