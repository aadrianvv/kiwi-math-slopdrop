import KiwiLean.R033.InitialRange
import KiwiLean.R033.InitialBalance
import KiwiLean.R033.InitialClip
import KiwiLean.R033.InitialError

/-! Overlap converts approximation after a refresh into contraction of the means. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialAverage_step (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (f : InitialObservable F) {k : ℕ} (h : f.length ≤ k)
    {A : Set (DyadicWorld F)} (ma : MeasurableSet A) (pos : W A ≠ 0)
    {U : Set (DyadicWorld F)} (mu : MeasurableSet U)
    {E : Set (DyadicWorld F)} {c b : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (bp : 0 < b) (price : c*b ≤ W.real E)
    (good : ∀ z ∈ U, E ⊆ initialSection k A z ∧ W.real (initialSection k A z) ≤ b)
    (g : InitialObservable F) :
    let V := ProbabilityTheory.cond W A
    let a := c * initialAverage W f E
    |(∫ z, f.read z ∂V) - (a + (1-c) * ∫ z, (g.clip a c hc.2).read z ∂V)| ≤
      (∫ z, |initialAverage W f (initialSection k A z) - g.read z| ∂V) + c * V.real Uᶜ := by
  intro V a
  let : IsProbabilityMeasure V := cond_isProbabilityMeasure pos
  let m := fun z => initialAverage W f (initialSection k A z)
  have im : Integrable m V := (integrable_const (1:ℝ)).mono'
    (initialAverage_meas W f k ma).aestronglyMeasurable (ae_of_all _ fun z => by
      have b : m z ∈ Icc 0 1 := initialAverage_mem W f _
      rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2)
  have iu : Integrable (Uᶜ.indicator (1 : DyadicWorld F → ℝ)) V :=
    (integrable_const (1:ℝ)).indicator mu.compl
  have iv := ((g.clip a c hc.2).integrable V).const_mul (1-c)
  have ij : Integrable (fun z => a + (1-c) * (g.clip a c hc.2).read z) V := (integrable_const (μ:=V) a).add iv
  have ha : a ∈ Icc 0 c := by
    have e := initialAverage_mem W f E
    exact ⟨mul_nonneg hc.1.le e.1,mul_le_of_le_one_right hc.1.le e.2⟩
  have ia : (∫ _ : DyadicWorld F, a ∂V) = a := by simp
  have eq : a + (1-c) * (∫ z, (g.clip a c hc.2).read z ∂V) =
      ∫ z, a + (1-c) * (g.clip a c hc.2).read z ∂V := by
    rw [integral_add (integrable_const a) iv,ia,integral_const_mul]
  rw [initialAverage_balance W ind f h ma,eq]
  change |(∫ z, m z ∂V) - _| ≤ (∫ z, |m z - g.read z| ∂V) + _
  rw [←integral_sub im ij,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have it : Integrable (fun z => |m z - g.read z|) V := (im.sub (g.integrable V)).abs
  rw [←integral_indicator_one mu.compl,←integral_const_mul,←integral_add it (iu.const_mul c)]
  apply integral_mono (im.sub ij).norm (it.add (iu.const_mul c))
  intro z
  simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
  exact g.clip_error hc.2 ha z (initialAverage_mem W f _) fun hz =>
    initialAverage_range W f hc.1 bp price (good z hz).1 (good z hz).2

#print axioms initialAverage_step
end KiwiLean.R033
