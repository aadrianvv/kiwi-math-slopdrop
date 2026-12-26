import KiwiLean.R033.PhysicalAggregateMoment
import KiwiLean.R033.MarkBudget
import KiwiLean.R033.PrefixCutGeometry

/-! A summable budget for the actual clipped perturbation marks.
Both the logarithmic coupling error and the reflected Brownian charge
are included before taking powers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def interiorMark (F : FBM (1/2)) (h i : ℕ) (z : DyadicWorld F) : ℝ :=
  physicalErrorMark F (2^i) ((h:ℝ)+2) (z i)

theorem interiorMark_meas (F : FBM (1/2)) (h i : ℕ) : Measurable (interiorMark F h i) :=
  (errorMark_meas F _ _).comp (measurable_pi_apply i)

theorem transferLevel_pos (p : ℝ) (N i : ℕ) : 0 < transferLevel p N i := by
  unfold transferLevel; positivity

theorem interior_mark_budget (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {γ B : ℝ} (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {p r a : ℝ} (pn : 0 ≤ p) (rp : 0 < r) (an : 0 ≤ a) (expo : 1 < r*(γ-2*p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ,
      let N := prefixCover h
      (∀ i : ℕ, Integrable (fun z => interiorMark F h i z ^ 2) W) ∧
      (∑ i ∈ range N, (1+2*transferLevel p N i)^a *
        ((∫ z, interiorMark F h i z ^ 2 ∂W) / (transferLevel p N i)^2)^r) ≤ C := by
  let G := ∫ w, ‖F.block 1 w‖^2 ∂F.μ
  let D := max (3*B) (6*G)
  have dn : 0 ≤ D := (by positivity : 0 ≤ 3*B).trans (le_max_left ..)
  obtain ⟨C,cn,cost⟩ := uniform_physical_mark_budget pn rp an dn expo
  refine ⟨C,cn,?_⟩
  intro h N
  let R := (h:ℝ)+2
  have pos : 0 < R := by unfold R; positivity
  have E (i : ℕ) := stream_error_moment F W noise (i:=i) pos (I i).1
  refine ⟨fun i => (E i).1,cost N (prefixCover_size h)
    (fun i => ∫ z, interiorMark F h i z ^ 2 ∂W)
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) ?_⟩
  intro i _
  apply (E i).2.trans
  rw [mul_add]
  apply add_le_add
  · have m := mul_le_mul_of_nonneg_left (I i).2 (by norm_num : (0:ℝ) ≤ 3)
    rw [rpow_neg (by positivity : 0 ≤ (i:ℝ)+1),←div_eq_mul_inv]
    rw [←mul_div_assoc] at m
    exact m.trans (div_le_div_of_nonneg_right
      (le_max_left ..) (by positivity))
  · push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 6*G ≤ D from le_max_right ..)
      (by positivity : 0 ≤ 2*(2:ℝ)^i/R))
    unfold G
    exact le_of_eq (by ring)

#print axioms interior_mark_budget
end KiwiLean.R033
