module

public import KiwiLean.R400.FixedMuDomain
public import KiwiLean.R400.FixedHarmonicMaximum

@[expose] public section

/-!
# Harmonic comparison on the exact fixed-count domain

The auxiliary logarithms control both deleted ends without assuming
a boundary measure for either. On annular truncations the weak
maximum principle compares W₀ with the actual Dirichlet boundary
data. Identifying that solution with BE's source harmonic measure
is a separate input, not the comparison inequality itself.
-/

namespace KiwiLean.R400.FixedMuComparison

open Set Filter Metric InnerProductSpace
open scoped Topology
open FixedMuArithmetic FixedMuBarrier FixedMuDomain FixedHarmonicMaximum
noncomputable section

/-- Boundary data for the total harmonic measure of the two inner
edges. No value at either deleted end is requested. -/
structure InnerDirichletData (u : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd u modelDomain
  continuous : ContinuousOn u closedModel
  nonnegative : ∀ z ∈ closedModel, 0 ≤ u z
  outer : ∀ z ∈ closedModel, z.re = 0 → u z = 0
  inner : ∀ z ∈ closedModel, z.re = 1 ∨ (involution z).re = 1 → u z = 1

def truncation (R : ℝ) : Set ℂ :=
  modelDomain ∩ {z | R⁻¹ < ‖z‖} ∩ {z | ‖z‖ < R}

def closedTruncation (R : ℝ) : Set ℂ :=
  closedModel ∩ {z | R⁻¹ ≤ ‖z‖} ∩ {z | ‖z‖ ≤ R}

theorem truncation_open (R : ℝ) : IsOpen (truncation R) :=
  (model_open.inter (isOpen_lt continuous_const continuous_norm)).inter
    (isOpen_lt continuous_norm continuous_const)

theorem truncation_bounded (R : ℝ) : Bornology.IsBounded (truncation R) := by
  apply (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact hz.2.le

theorem closedTruncation_closed {R : ℝ} (positive : 0 < R) : IsClosed (closedTruncation R) := by
  let K : Set ℂ := {z | 0 ≤ z.re} ∩ {z | z.re ≤ 1} ∩ {z | R⁻¹ ≤ ‖z‖} ∩ {z | ‖z‖ ≤ R}
  have closedK : IsClosed K :=
    (((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
       (isClosed_le continuous_const continuous_norm)).inter
      (isClosed_le continuous_norm continuous_const)
  have ne (z : ℂ) (hz : z ∈ K) : z ≠ 0 :=
    norm_pos_iff.mp ((inv_pos.mpr positive).trans_le hz.1.2)
  have qc : ContinuousOn (Complex.re ∘ involution) K :=
    fun z hz => (Complex.continuous_re.continuousAt.comp
      (involution_analyticAt (ne z hz)).continuousAt).continuousWithinAt
  have eq : closedTruncation R = K ∩ (Complex.re ∘ involution) ⁻¹' Iic 1 := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨⟨⟨hz.1.1.2.1, hz.1.1.2.2.1⟩, hz.1.2⟩, hz.2⟩, hz.1.1.2.2.2⟩
    · rintro ⟨hz, qz⟩
      exact ⟨⟨⟨ne z hz, hz.1.1.1, hz.1.1.2, qz⟩, hz.1.2⟩, hz.2⟩
  rw [eq]
  exact qc.preimage_isClosed_of_isClosed closedK isClosed_Iic

theorem closure_truncation_subset {R : ℝ} (positive : 0 < R) :
    closure (truncation R) ⊆ closedTruncation R := by
  refine closure_minimal ?_ (closedTruncation_closed positive)
  intro z hz
  have near : R⁻¹ < ‖z‖ := hz.1.2
  have far : ‖z‖ < R := hz.2
  exact ⟨⟨model_subset_closed hz.1.1, near.le⟩, far.le⟩

theorem frontier_truncation_cases {R : ℝ} (positive : 0 < R) {z : ℂ}
    (hz : z ∈ frontier (truncation R)) :
    z ∈ closedModel ∧
      (z.re = 0 ∨ z.re = 1 ∨ (involution z).re = 1 ∨ ‖z‖ = R⁻¹ ∨ ‖z‖ = R) := by
  have inClosed := closure_truncation_subset positive (frontier_subset_closure hz)
  have model := inClosed.1.1
  refine ⟨model, ?_⟩
  by_contra! no
  have inside : z ∈ truncation R :=
    ⟨⟨⟨model.1, lt_of_le_of_ne model.2.1 (Ne.symm no.1),
      lt_of_le_of_ne model.2.2.1 no.2.1, lt_of_le_of_ne model.2.2.2 no.2.2.1⟩,
      lt_of_le_of_ne inClosed.1.2 (Ne.symm no.2.2.2.1)⟩,
      lt_of_le_of_ne inClosed.2 no.2.2.2.2⟩
  rw [frontier, (truncation_open R).interior_eq] at hz
  exact hz.2 inside

private theorem log_far_enough {R eps : ℝ} (ep : 0 < eps)
    (big : 2 * Real.exp (5/eps) ≤ R) : 5 ≤ eps * Real.log (R/2) := by
  have gt : Real.exp (5/eps) ≤ R/2 := by linarith
  have takeLog := Real.log_le_log (Real.exp_pos (5/eps)) gt
  rw [Real.log_exp] at takeLog
  simpa only [mul_comm] using (div_le_iff₀ ep).mp takeLog

/-- Actual comparison W₀ ≤ u in the transformed domain. No continuity
at zero or infinity and no bound on the size of the domain are assumed. -/
theorem sourceW_le_Dirichlet {u : ℂ → ℝ} (data : InnerDirichletData u)
    {z : ℂ} (hz : z ∈ modelDomain) : sourceW z ≤ u z := by
  by_contra! gap
  let g := sourceW z - u z
  have gPos : 0 < g := sub_pos.mpr gap
  have zn : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have Bnonneg := endBarrier_nonneg (model_subset_closed hz)
  let eps := g / (2 * (1 + endBarrier z))
  have Bpos : 0 < 2 * (1 + endBarrier z) := by linarith
  have ep : 0 < eps := div_pos gPos Bpos
  let R := max (2 * Real.exp (5/eps)) (max (1 + ‖z‖) (1 + ‖z‖⁻¹))
  have rpos : 0 < R := (by positivity : (0 : ℝ) < 2 * Real.exp (5/eps)).trans_le (le_max_left _ _)
  have far : 2 * Real.exp (5/eps) ≤ R := le_max_left _ _
  have above : ‖z‖ < R := (by linarith : ‖z‖ < 1 + ‖z‖).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have below : R⁻¹ < ‖z‖ := by
    have hr : ‖z‖⁻¹ < R := (by linarith : ‖z‖⁻¹ < 1 + ‖z‖⁻¹).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [← one_div] at hr ⊢
    apply (div_lt_iff₀ rpos).mpr
    have one := (div_lt_iff₀ zn).mp hr
    simpa only [mul_comm] using one
  have zTrunc : z ∈ truncation R := ⟨⟨hz, below⟩, above⟩
  let F := fun w => sourceW w - u w - eps * endBarrier w
  have contB : ContinuousOn F (closure (truncation R)) := by
    have c : ContinuousOn F closedModel :=
      (sourceW_continuousOn_closed.sub data.continuous).sub
        (continuousOn_const.mul endBarrier_continuousOn_closed)
    exact c.mono ((closure_truncation_subset rpos).trans (inter_subset_left.trans inter_subset_left))
  have harmonicF : HarmonicOnNhd F (truncation R) := by
    intro w hw
    have inD := hw.1.1
    have model := model_subset_closed inD
    exact ((sourceW_harmonicAt model).sub (data.harmonic w inD)).sub
      ((endBarrier_harmonicAt model).const_smul (c := eps))
  have boundary (w : ℂ) (hw : w ∈ frontier (truncation R)) : F w ≤ 0 := by
    change sourceW w - u w - eps * endBarrier w ≤ 0
    obtain ⟨model, cases⟩ := frontier_truncation_cases rpos hw
    have u0 := data.nonnegative w model
    have eB : 0 ≤ eps * endBarrier w :=
      mul_nonneg ep.le (endBarrier_nonneg model)
    have crude := sourceW_bounded_above model
    have logFar := log_far_enough ep far
    rcases cases with extEdge | oneEdge | otherEdge | near | distant
    · have w0 := sourceW_outer_zero extEdge
      have uZero := data.outer w model extEdge
      linarith
    · have w1 := sourceW_inner_le_one model.1 (Or.inl oneEdge)
      have uOne := data.inner w model (Or.inl oneEdge)
      linarith
    · have w1 := sourceW_inner_le_one model.1 (Or.inr otherEdge)
      have uOne := data.inner w model (Or.inr otherEdge)
      linarith
    · have qNorm : ‖involution w‖ = R / 2 := by
        rw [involution_norm, near]
        field_simp [rpos.ne']
      have qb := endBarrier_ge_log_involution_norm model
      rw [qNorm] at qb
      have eBlarge := mul_le_mul_of_nonneg_left qb ep.le
      linarith
    · have wb := endBarrier_ge_log_norm model
      rw [distant] at wb
      have half : R/2 ≤ R := by linarith
      have logHalf := Real.log_le_log (by positivity : 0 < R/2) half
      have eBlarge := mul_le_mul_of_nonneg_left (logHalf.trans wb) ep.le
      linarith
  have compare := harmonic_le_of_frontier_le (truncation_open R) (truncation_bounded R)
    harmonicF contB boundary zTrunc
  have little : eps * endBarrier z < g := by
    unfold eps
    rw [div_mul_eq_mul_div, div_lt_iff₀ Bpos]
    nlinarith [mul_pos gPos (show 0 < 2 + endBarrier z by linarith)]
  change g - eps * endBarrier z ≤ 0 at compare
  linarith

/-- The proved rational lower comparison at the exact evaluation
point used in FIXED-COUNTS.md §6. -/
theorem center_comparison {u : ℂ → ℝ} (data : InnerDirichletData u)
    {omega : ℝ} (actual : u ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 2 * omega) :
    centerValue ≤ 2 * omega := by
  rw [← actual, ← sourceW_center_eq]
  exact sourceW_le_Dirichlet data center_in_model

end
end KiwiLean.R400.FixedMuComparison
