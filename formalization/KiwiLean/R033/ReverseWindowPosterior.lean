import KiwiLean.R033.ReverseSlabPosterior
import KiwiLean.R033.ReverseWindowProfiles

/-! A common posterior bound controls the two complementary exponential
profiles and the compact-open modulus at every cut of any real window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_block_integrable (F : FBM (1/2)) (l s : ℝ) {K : ℕ} (i : Fin K) :
    Integrable (fun w : Fin K → F.Ω =>
      blockHeight F (reverseLevel l s (i.val+1)) (w i)) (reverseWindowMeasure F K) := by
  let a := reverseLevel l s (i.val+1)
  have pres : MeasurePreserving (fun w : Fin K → F.Ω => w i) (reverseWindowMeasure F K) F.μ :=
    measurePreserving_eval _ i
  have lp : MemLp (blockHeight F a) 2 F.μ := (memLp_two_iff_integrable_sq
    (blockHeight_meas F a).aestronglyMeasurable).mpr (blockHeight_moment F (reverseLevel_pos ..) 2).1
  exact pres.hasLaw.integrable_comp (lp.integrable (by norm_num))

theorem reverseWindow_posterior (F : FBM.{0} (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l s : ℝ} {K : ℕ}, l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ {f : ℝ → ℝ}, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) → ∀ j,
      let W := reverseWindowMeasure F K
      let A := reverseWindowEvent F l s K f
      let H := reverseWindowHeight F l s K j
      Integrable H W ∧ (∫ w in A, H w ∂W)/W.real A ≤ C := by
  obtain ⟨C,cp,price⟩ := reverse_slab_posterior F
  let r := exp (-(log 2)/2)
  have ru : r < 1 := exp_lt_one_iff.mpr (by linarith only [log_pos (by norm_num : (1:ℝ) < 2)])
  have cn : 0 ≤ 2*C := by positivity
  refine ⟨2*C*(2*(1-r)⁻¹),mul_nonneg cn (mul_nonneg (by norm_num)
    (inv_nonneg.mpr (sub_nonneg.mpr ru.le))),?_⟩
  intro l s K wide cover f cf fp j W A H
  let g := fun i : ℕ => fun w : Fin K → F.Ω =>
    if h : i < K then 2 * blockHeight F (reverseLevel l s (i+1)) (w ⟨i,h⟩) else 0
  have mg (i : ℕ) (h : i < K) : Integrable (g i) W := by
    simp only [g,dite_eq_left h]
    exact (reverse_block_integrable F l s ⟨i,h⟩).const_mul _
  have bound (i : ℕ) (h : i < K) : (∫ w in A, g i w ∂W)/W.real A ≤ 2*C := by
    simp only [g,dite_eq_left h,integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (price wide cover cf fp ⟨i,h⟩) (by norm_num)
  constructor
  · exact integrable_finsetSum _ (fun i _ =>
      ((reverse_block_integrable F l s i).const_mul _).mul_const _)
  let u := fun i : ℕ => log 2 + i * log 2
  have eq : H = fun w => cutHeight (Finset.range K) u (fun i => g i w) (u j) := by
    funext w
    rw [cutHeight,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [reverseSlabHeight,g,dite_eq_left i.isLt]
    rw [show reverseClock s i.val - reverseClock s j = -(u i.val-u j) by
      unfold u reverseClock; ring,abs_neg]
  rw [eq]
  exact dyad_cut_height_price W A g _ cn K j mg bound

#print axioms reverseWindow_posterior
end KiwiLean.R033
