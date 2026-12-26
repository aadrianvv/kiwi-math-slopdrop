import KiwiLean.R033.InitialOverlap

/-! The common component bounds the range of every section average. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialAverage_range (W : Measure (DyadicWorld F)) [IsFiniteMeasure W]
    (f : InitialObservable F) {B E : Set (DyadicWorld F)} {c b : ℝ} (cp : 0 < c)
    (bp : 0 < b) (price : c*b ≤ W.real E) (sub : E ⊆ B) (cap : W.real B ≤ b) :
    initialAverage W f B ∈ Icc (c * initialAverage W f E) (c * initialAverage W f E + (1-c)) := by
  have H (g : InitialObservable F) : c * initialAverage W g E ≤ initialAverage W g B := by
    have pb := (mul_pos cp bp).trans_le (price.trans (measureReal_mono sub))
    apply le_of_mul_le_mul_left _ pb
    rw [initialAverage_mul,←mul_assoc]
    refine le_trans (b := W.real E * initialAverage W g E) (mul_le_mul_of_nonneg_right ?_ (initialAverage_mem W g E).1) ?_
    · exact (mul_le_mul_of_nonneg_right cap cp.le).trans (by rwa [mul_comm])
    rw [initialAverage_mul]
    exact setIntegral_mono_set (g.integrable W).integrableOn
      (ae_of_all _ fun z => (g.bounds z).1) (Eventually.of_forall sub)
  refine ⟨H f,?_⟩
  let g : InitialObservable F := ⟨fun z => 1 - f.read z, f.length,
    measurable_const.sub f.meas,fun z => ⟨sub_nonneg.mpr (f.bounds z).2,
      sub_le_self _ (f.bounds z).1⟩,fun x y h => by rw [f.same x y h]⟩
  have neg (D : Set (DyadicWorld F)) (p : 0 < W.real D) :
      initialAverage W g D = 1 - initialAverage W f D := by
    apply mul_left_cancel₀ p.ne'
    rw [initialAverage_mul,mul_sub,mul_one,initialAverage_mul]
    change (∫ x in D, 1 - f.read x ∂W) = _
    rw [integral_sub (integrable_const _) (f.integrable _),setIntegral_const,smul_eq_mul,mul_one]
  have pe := (mul_pos cp bp).trans_le price
  have hh := H g
  rw [neg E pe,neg B (pe.trans_le (measureReal_mono sub))] at hh
  linarith

#print axioms initialAverage_range
end KiwiLean.R033
