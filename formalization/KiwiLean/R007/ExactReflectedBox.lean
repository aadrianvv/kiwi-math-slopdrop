import KiwiLean.R007.ExactRawTails
import KiwiLean.R007.ExactLowTripleCoordinatesBounds
import KiwiLean.R007.ExactQuarterMassCap

/-! Compact containment for the three coordinates. The final cut controls
both the negative area contrast and the largest possible positive slope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature Gaussian BlockApprox
open scoped ENNReal NNReal Topology

theorem reflected_triple_box {M R X : ℝ} {m : ℕ} (hm : 0 < m) (mp : 0 < M)
    (lo : M/8 ≤ m) (hi : (m:ℝ) ≤ M) (rn : 0 ≤ R) (xp : 0 < X)
    (v : ArrayPair m) (s : -R ≤ (normalizedLowTriple M mp hm v.swap).1)
    (sum : |wingTotal M mp v| ≤ X) (gap : lastWingContrast m M v ≤ X) :
    normalizedLowTriple M mp hm v.swap ∈ tripleBox (16*(R+5*X)) := by
  have sm := sqrt_pos.mpr mp
  have lower : -R ≤ rdgap m v/(M*sqrt M) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (((slope_reflection hm mp (-R) v).mp s) m hm le_rfl)
    unfold slopeThreshold
    rw [mul_comm M, ← mul_assoc]
    exact mul_le_mul_of_nonpos_left hi (mul_nonpos_of_nonpos_of_nonneg (by linarith) sm.le)
  have upper : rdgap m v/(M*sqrt M) ≤ 4*X := by
    have one : (1:ℝ) ≤ m := by exact_mod_cast hm
    have den : sqrt ((m:ℝ)+1) ≤ 2*sqrt M :=
      calc _ ≤ sqrt (4*M) := sqrt_le_sqrt (by linarith)
           _ = _ := by rw [sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num
    unfold lastWingContrast at gap
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at gap
    apply (div_le_iff₀ (by positivity)).mpr
    calc _ ≤ _ := gap
         _ ≤ X*(2*sqrt M)*(2*M) := by gcongr
         _ = _ := by ring
  rw [true_centered_area_diff mp] at lower upper
  unfold wingTotal at sum
  obtain ⟨neg,pos⟩ := abs_le.mp sum
  have a : |centeredWingMark M mp v.1| ≤ R+5*X := abs_le.mpr (by constructor <;> linarith)
  have b : |centeredWingMark M mp v.2| ≤ R+5*X := abs_le.mpr (by constructor <;> linarith)
  rcases le_total 0 (cutTolerance hm (contrastRow v.swap)) with h|h
  · exact realized_triple_bounds mp (by positivity) hm lo v.swap h b a
  have z : (normalizedLowTriple M mp hm v.swap).1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h sm.le
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact abs_le.mp (b.trans (by linarith))
  · exact abs_le.mp (a.trans (by linarith))

#print axioms reflected_triple_box
end KiwiLean.R007.BlockFourier.MacroBridge
