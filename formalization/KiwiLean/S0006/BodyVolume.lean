import KiwiLean.S0006.SliceBounds
import KiwiLean.S0006.Distance
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

/-! S0006: volume estimates for the actual product-coordinate hourglass,
using two explicit rectangles. No polar integration or spherical-density
assumption is needed for either peak concentration or the latitude tail. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology symmDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
  [(volume : Measure F).IsAddHaarMeasure]

noncomputable def productBody (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  {p | ‖p.2‖^2 ≤ sliceRadiusSq p.1}

noncomputable def goodRadius : ℝ := Real.sqrt lowSq
noncomputable def badRadius : ℝ := Real.sqrt highSq
noncomputable def rho : ℝ := badRadius / goodRadius

lemma goodRadius_pos : 0 < goodRadius := Real.sqrt_pos.2 lowSq_pos
lemma badRadius_pos : 0 < badRadius := Real.sqrt_pos.2 highSq_pos
lemma rho_pos : 0 < rho := div_pos badRadius_pos goodRadius_pos
lemma rho_lt_one : rho < 1 := (div_lt_one goodRadius_pos).2 (Real.sqrt_lt_sqrt highSq_pos.le highSq_lt_lowSq)

noncomputable def lowerRect (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  Icc (71/100 : ℝ) (73/100) ×ˢ closedBall (0 : F) goodRadius

noncomputable def upperRect (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  Icc (-5/2 : ℝ) (5/2) ×ˢ closedBall (0 : F) badRadius

noncomputable def positiveBand (F : Type*) : Set (ℝ × F) := peakBand (F := F) (3/4)
noncomputable def negativeBand (F : Type*) : Set (ℝ × F) := Prod.fst ⁻¹' Icc (-33/40 : ℝ) (-27/40)

noncomputable def latitudeTail (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  {p | (4/9:ℝ)*(p.1^2+‖p.2‖^2) ≤ p.1^2}

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma lowerRect_subset_body : lowerRect F ⊆ productBody F := by
  intro p hp
  have hy : ‖p.2‖ ≤ goodRadius := by
    simpa [mem_closedBall, dist_zero_right] using hp.2
  have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [goodRadius, Real.sq_sqrt lowSq_pos.le] at hy'
  exact hy'.trans (slice_inside_gap p.1 hp.1.1 hp.1.2)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma productBody_height (p : ℝ × F) (hp : p ∈ productBody F) : |p.1| ≤ 5/2 := by
  exact height_bound p.1 ((sq_nonneg ‖p.2‖).trans hp)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma body_outside_subset_upper :
    productBody F \ (positiveBand F ∪ negativeBand F) ⊆ upperRect F := by
  intro p hp
  have hz := productBody_height p hp.1
  have hout : |p.1| ≤ 27/40 ∨ 33/40 ≤ |p.1| := by
    by_contra! h
    have hpos : p ∉ positiveBand F := fun hmem => hp.2 (Or.inl hmem)
    have hneg : p ∉ negativeBand F := fun hmem => hp.2 (Or.inr hmem)
    by_cases hz₀ : 0 ≤ p.1
    · rw [abs_of_nonneg hz₀] at h
      apply hpos
      change (9/10:ℝ)*(3/4) ≤ p.1 ∧ p.1 ≤ (11/10:ℝ)*(3/4)
      constructor <;> linarith
    · rw [abs_of_neg (lt_of_not_ge hz₀)] at h
      apply hneg
      change (-33/40:ℝ) ≤ p.1 ∧ p.1 ≤ -27/40
      constructor <;> linarith
  have hy : ‖p.2‖^2 ≤ highSq := hp.1.trans (slice_outside_gap p.1 hout)
  have hy' : ‖p.2‖ ≤ badRadius := by
    rw [badRadius, ← Real.sqrt_sq (norm_nonneg p.2)]
    exact Real.sqrt_le_sqrt hy
  refine ⟨?_, by simpa [mem_closedBall,dist_zero_right] using hy'⟩
  exact ⟨by linarith [(abs_le.mp hz).1], (abs_le.mp hz).2⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma body_bad_latitude_subset_upper : productBody F ∩ latitudeTail F ⊆ upperRect F := by
  intro p hp
  have hz := productBody_height p hp.1
  have hy : ‖p.2‖^2 ≤ highSq := bad_latitude_slice p.1 (‖p.2‖^2) hp.1 hp.2
  have hy' : ‖p.2‖ ≤ badRadius := by
    rw [badRadius, ← Real.sqrt_sq (norm_nonneg p.2)]
    exact Real.sqrt_le_sqrt hy
  refine ⟨?_, by simpa [mem_closedBall,dist_zero_right] using hy'⟩
  exact ⟨by linarith [(abs_le.mp hz).1], (abs_le.mp hz).2⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma productBody_closed : IsClosed (productBody F) := by
  apply isClosed_le (continuous_norm.comp continuous_snd |>.pow 2)
  unfold sliceRadiusSq
  fun_prop

omit [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma productBody_compact : IsCompact (productBody F) := by
  have H : productBody F ⊆ Icc (-5/2 : ℝ) (5/2) ×ˢ closedBall (0 : F) (Real.sqrt (25/24)) := by
    intro p hp
    have hy : ‖p.2‖^2 ≤ 25/24 := hp.trans (slice_peak p.1)
    have hy' : ‖p.2‖ ≤ Real.sqrt (25/24) := by
      rw [← Real.sqrt_sq (norm_nonneg p.2)]; exact Real.sqrt_le_sqrt hy
    refine ⟨?_, by simpa [mem_closedBall, dist_zero_right] using hy'⟩
    have hz := abs_le.mp (productBody_height p hp)
    exact ⟨by linarith [hz.1], hz.2⟩
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset productBody_closed H

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] in
lemma productBody_reflection (p : ℝ × F) (hp : p ∈ productBody F) : (-p.1,p.2) ∈ productBody F := by
  change ‖p.2‖^2 ≤ sliceRadiusSq (-p.1)
  change ‖p.2‖^2 ≤ sliceRadiusSq p.1 at hp
  simpa only [sliceRadiusSq, neg_sq] using hp

lemma rectangle_volume (a b r : ℝ) (hab : a ≤ b) (hr : 0 ≤ r) :
    (volume : Measure (ℝ × F)).real (Icc a b ×ˢ closedBall (0:F) r) =
      (b-a)*r^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1) := by
  change ((volume : Measure ℝ).prod (volume : Measure F)).real _ = _
  rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hab, addHaar_real_closedBall' _ _ hr]
  ring

lemma lower_volume : (volume : Measure (ℝ × F)).real (lowerRect F) =
    (1/50:ℝ)*goodRadius^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1) := by
  rw [lowerRect, rectangle_volume _ _ _ (by norm_num) goodRadius_pos.le]
  ring

lemma upper_volume : (volume : Measure (ℝ × F)).real (upperRect F) =
    5*badRadius^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1) := by
  rw [upperRect, rectangle_volume _ _ _ (by norm_num) badRadius_pos.le]
  ring

omit [BorelSpace F] in
lemma unitBall_vol_pos : 0 < (volume : Measure F).real (closedBall 0 1) := by
  have hp : 0 < (volume : Measure F) (ball 0 1) :=
    isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

lemma productBody_vol_pos : 0 < (volume : Measure (ℝ × F)).real (productBody F) := by
  have h := measureReal_mono (μ := (volume : Measure (ℝ × F))) lowerRect_subset_body productBody_compact.measure_lt_top.ne
  rw [lower_volume] at h
  have hp : 0 < goodRadius^(Module.finrank ℝ F) := pow_pos goodRadius_pos _
  exact (mul_pos (mul_pos (by norm_num) hp) (unitBall_vol_pos (F := F))).trans_le h

/-- Exponential volume comparison based solely on the two explicit rectangles. -/
theorem tail_volume_bound (A : Set (ℝ × F)) (hA : A ⊆ upperRect F) :
    volume.real A ≤ 250*rho^(Module.finrank ℝ F)*volume.real (productBody F) := by
  have hA' := measureReal_mono (μ := (volume : Measure (ℝ × F))) hA
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  have hT := measureReal_mono (μ := (volume : Measure (ℝ × F))) lowerRect_subset_body productBody_compact.measure_lt_top.ne
  rw [upper_volume] at hA'
  rw [lower_volume] at hT
  calc
    _ ≤ 5*badRadius^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1) := hA'
    _ = 250*rho^(Module.finrank ℝ F)*((1/50:ℝ)*goodRadius^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1)) := by
      rw [rho, div_pow]
      field_simp [pow_ne_zero _ goodRadius_pos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) (pow_nonneg rho_pos.le _))

theorem outside_peak_volume_bound :
    volume.real (productBody F \ (positiveBand F ∪ negativeBand F)) ≤
      250*rho^(Module.finrank ℝ F)*volume.real (productBody F) :=
  tail_volume_bound _ body_outside_subset_upper

theorem latitude_volume_bound :
    volume.real (productBody F ∩ latitudeTail F) ≤
      250*rho^(Module.finrank ℝ F)*volume.real (productBody F) :=
  tail_volume_bound _ body_bad_latitude_subset_upper

end KiwiLean.S0006
