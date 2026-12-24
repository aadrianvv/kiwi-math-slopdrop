import KiwiLean.S0005.CutTests

/-! S0005. Every choice of quadrant admits a bounded Brownian step
ending between one and two units along each chosen coordinate. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def signBox (b : Bool) : Set ℝ := if b then Ioo 1 2 else Ioo (-2) (-1)

theorem signBox_meas (b : Bool) : MeasurableSet (signBox b) := by
  cases b <;> exact measurableSet_Ioo

theorem signBox_pos (b : Bool) : 0 < gaussianReal 0 1 (signBox b) := by
  apply pos_of_ne_zero
  intro h
  have H := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  cases b <;> norm_num [signBox,Real.volume_Ioo] at H

def signTest (b : Bool × Bool) : Set Curve :=
  {p | (p 1).re ∈ signBox b.1 ∧ (p 1).im ∈ signBox b.2}

theorem signTest_meas (b : Bool × Bool) : MeasurableSet (signTest b) := by
  have e : Measurable (fun p : Curve => p 1) := measurable_pi_apply _
  exact ((Complex.continuous_re.measurable.comp e) (signBox_meas b.1)).inter
    ((Complex.continuous_im.measurable.comp e) (signBox_meas b.2))

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem signTest_pos (h : Brownian μ W) (b : Bool × Bool) : 0 < mass μ W (signTest b) := by
  let S := {z : ℂ | z.re ∈ signBox b.1 ∧ z.im ∈ signBox b.2}
  have me : MeasurableSet S := (Complex.continuous_re.measurable (signBox_meas _)).inter
    (Complex.continuous_im.measurable (signBox_meas _))
  have e : history W 1 ⁻¹' signTest b = W 1 ⁻¹' S := by
    ext ω
    simp [signTest,S,history_eval (s:=1) ⟨zero_le_one,le_rfl⟩]
  have F : planeStep 1 ⁻¹' S = signBox b.1 ×ˢ signBox b.2 := by ext; simp [S,planeStep]
  rw [mass,pos_real,e,←Measure.map_apply (h.at_meas 1) me,
    (h.law_eval zero_lt_one le_rfl).map_eq,planeNormal,
    Measure.map_apply (planeStep_meas _) me,F,normalPair,Measure.prod_prod]
  exact ENNReal.mul_pos (signBox_pos _).ne' (signBox_pos _).ne'

theorem signs (h : Brownian μ W) : ∃ K : ℝ, 0 < K ∧
    ∀ b : Bool × Bool, 0 < mass μ W (signTest b ∩ tube 0 0 K) := by
  choose r hr using fun b => bounded_part h (signTest_pos h b)
  let K := ((Finset.univ.sup r : ℕ) : ℝ) + 1
  refine ⟨K,by unfold K; positivity,fun b => lt_of_lt_of_le (hr b) (measureReal_mono ?_)⟩
  have hK : (r b:ℝ) ≤ K := by
    have hu : r b ≤ Finset.univ.sup r := Finset.le_sup (f:=r) (Finset.mem_univ _)
    exact (Nat.cast_le.mpr hu).trans (le_add_of_nonneg_right zero_le_one)
  rintro ω ⟨hw,hs⟩
  exact ⟨hw,fun i => ⟨(hs i).1.trans hK,(hs i).2.trans hK⟩⟩

def correction (b : Bool) : Set ℝ := if b then Iic 0 else Ici 0

theorem correction_meas (b : Bool) : MeasurableSet (correction b) := by
  cases b
  · exact measurableSet_Ici
  · exact measurableSet_Iic

theorem correction_exists (x : ℝ) : ∃ b, x ∈ correction b := by
  rcases le_total x 0 with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem correction_bound {b : Bool} {v u δ w : ℝ} (hd : 0 ≤ δ)
    (hv : |v| ≤ 3*δ) (hs : v ∈ correction b) (hu : u ∈ signBox b) (hw : |w| ≤ δ) :
    |v+δ*u-w| ≤ 3*δ := by
  rw [abs_le] at hv hw ⊢
  cases b
  · change 0 ≤ v at hs
    change -2 < u ∧ u < -1 at hu
    constructor <;> nlinarith
  · change v ≤ 0 at hs
    change 1 < u ∧ u < 2 at hu
    constructor <;> nlinarith

omit [IsProbabilityMeasure μ] in
theorem select_signs {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) {A : Set Ω}
    (m : MeasurableSet[window W 0 s] A) (p : 0 < μ A) :
    ∃ (b : Bool × Bool) (B : Set Ω), MeasurableSet[window W 0 s] B ∧ 0 < μ B ∧ B ⊆ A ∧
      ∀ ω ∈ B, (W s ω - W 0 ω).re - x*s ∈ correction b.1 ∧
        (W s ω - W 0 ω).im - y*s ∈ correction b.2 := by
  let E (b : Bool × Bool) := {ω | (W s ω - W 0 ω).re - x*s ∈ correction b.1 ∧
      (W s ω - W 0 ω).im - y*s ∈ correction b.2}
  have C : ∀ᵐ ω ∂μ, ω ∈ A → ∃ b, ω ∈ E b := by
    filter_upwards with ω _
    obtain ⟨i,hi⟩ := correction_exists ((W s ω - W 0 ω).re - x*s)
    obtain ⟨j,hj⟩ := correction_exists ((W s ω - W 0 ω).im - y*s)
    exact ⟨(i,j),hi,hj⟩
  obtain ⟨b,hb⟩ := restrict_positive p E C
  have M := win_diff (W:=W) (x:=s) (a:=0) (b:=s) (y:=0) ⟨hs,le_rfl⟩ ⟨le_rfl,hs⟩
  refine ⟨b,_,m.inter ?_,hb,inter_subset_left,fun _ h => h.2⟩
  exact (((Complex.continuous_re.measurable.comp M).sub measurable_const)
    (correction_meas _)).inter (((Complex.continuous_im.measurable.comp M).sub measurable_const)
      (correction_meas _))

#print axioms signs
end KiwiLean.S0005.Cut
