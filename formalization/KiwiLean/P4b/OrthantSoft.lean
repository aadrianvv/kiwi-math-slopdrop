import KiwiLean.P4b.Orthant
import KiwiLean.P4b.GaussianTensor

/-! A continuous soft constraint decreases to the closed orthant indicator.
Both estimates therefore hold even for singular Gaussian matrices. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

private def excess (x : ι → ℝ) : ℝ := ∑ i, max 0 (x i)

private lemma excess_nonneg (x : ι → ℝ) : 0 ≤ excess x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

private lemma excess_zero (x : ι → ℝ) : excess x = 0 ↔ x ≤ 0 := by
  rw [excess,Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_max_left (0:ℝ) (x i))]
  simp only [Finset.mem_univ,forall_const,max_eq_left_iff]
  rfl

private lemma excess_combo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : ι → ℝ) :
    excess (u • x + v • y) ≤ u * excess x + v * excess y := by
  simp only [excess,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_le_sum fun i _ ↦ max_le ?_ ?_
  · exact add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hu)
    (mul_le_mul_of_nonneg_left (le_max_right ..) hv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] (ι → ℝ))

private def soft (x : ι → ℝ) (n : ℕ) (z : E) := exp (-((n:ℝ) * excess (L z - x)))

private lemma soft_test (x : ι → ℝ) (n : ℕ) : Test (soft L x n) := by
  refine ⟨?_,fun _ ↦ exp_pos _,fun z ↦ exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _)))⟩
  unfold soft excess
  fun_prop

private lemma soft_combo (x y : ι → ℝ) (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (z w : E) :
    soft L x n z ^ u * soft L y n w ^ v ≤ soft L (u • x + v • y) n (u • z + v • w) := by
  simp only [soft,← exp_mul,← exp_add,exp_le_exp,map_add,map_smul]
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  linarith only [mul_le_mul_of_nonneg_left
    (excess_combo hu hv (L z-x) (L w-y)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

variable [MeasurableSpace E] (μ : Measure E) [BorelSpace E] [IsProbabilityMeasure μ]

private lemma soft_limit (x : ι → ℝ) :
    Tendsto (fun n ↦ ∫ z, soft L x n z ∂μ) atTop (𝓝 (Orthant L μ x)) := by
  have hm : MeasurableSet {z | L z ≤ x} := (isClosed_le L.continuous continuous_const).measurableSet
  rw [Orthant,← integral_indicator_one hm]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ (soft_test L x n).cont.aestronglyMeasurable) (integrable_const _)
  · intro n
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_pos ((soft_test L x n).pos z)]
      exact (soft_test L x n).le z
  exact Eventually.of_forall fun z ↦ by
    by_cases hz : L z ≤ x
    · have h0 := (excess_zero (L z-x)).2 (sub_nonpos.mpr hz)
      simpa only [soft,h0,mul_zero,neg_zero,exp_zero,Set.indicator_of_mem
        (show z ∈ {z | L z ≤ x} from hz),Pi.one_apply] using
        (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
    rw [Set.indicator_of_notMem (show z ∉ {z | L z ≤ x} from hz)]
    have hpos : 0 < excess (L z-x) := lt_of_le_of_ne (excess_nonneg _) fun he ↦
      hz (sub_nonpos.mp ((excess_zero _).mp he.symm))
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)

theorem orthant_pl (hp : PL μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (x y : ι → ℝ) :
    Orthant L μ x ^ u * Orthant L μ y ^ v ≤ Orthant L μ (u • x + v • y) := by
  apply le_of_tendsto_of_tendsto
    (((soft_limit L μ x).rpow_const (.inr hu)).mul ((soft_limit L μ y).rpow_const (.inr hv)))
    (soft_limit L μ _)
  exact Eventually.of_forall fun n ↦ hp hu hv hs (soft_test L x n) (soft_test L y n)
    (soft_test L _ n) (soft_combo L x y n hu hv)

theorem orthant_shift {w : E} {Q : ℝ} (hs : Shift μ w Q) (x : ι → ℝ) :
    Orthant L μ x ^ 2 ≤ exp Q * Orthant L μ (x - L w) := by
  apply le_of_tendsto_of_tendsto ((soft_limit L μ x).pow 2)
    ((soft_limit L μ (x-L w)).const_mul (exp Q))
  refine Eventually.of_forall fun n ↦ (hs (soft_test L x n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_pos Q).le
  have ht : Test (fun z ↦ (soft L x n (z+w))^2) :=
    (soft_test L x n).sq.comp (continuous_id.add continuous_const)
  apply integral_mono ht.int (soft_test L (x-L w) n).int
  intro z
  have eq : soft L x n (z+w) = soft L (x-L w) n z := by
    simp only [soft,map_add,sub_sub_eq_add_sub]
  change soft L x n (z+w)^2 ≤ soft L (x-L w) n z
  rw [eq,sq]
  exact mul_le_of_le_one_right ((soft_test L _ n).pos z).le ((soft_test L _ n).le z)

#print axioms orthant_pl
#print axioms orthant_shift
end
end KiwiLean.P4b.Gauss
