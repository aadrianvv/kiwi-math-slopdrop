module

public import KiwiLean.Wave5_6PoleSupport.RealRadiusTranslation

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter FormalMultilinearSeries
namespace KiwiLean.Wave5_6

/-- Pringsheim boundary obstruction, stated as the nonexistence of a
real-analytic extension agreeing on the positive interior segment.
This is sufficient to rule out a complex holomorphic extension. -/
theorem real_pringsheim_no_local_extension (a : ℕ → ℝ≥0) (R : ℝ≥0)
    (hR : (ofScalars ℝ (fun n => (a n:ℝ))).radius = R) (hRPos : 0 < R)
    (f : ℝ → ℝ) (η : ℝ≥0) (hη : 0 < η)
    (hAgree : ∀ t : ℝ, (R:ℝ)-η < t → t < R →
      f t = (ofScalars ℝ (fun n => (a n:ℝ))).sum t) :
    ¬ AnalyticAt ℝ f (R:ℝ) := by
  intro hAnalytic
  obtain ⟨q,r,hq⟩ := hAnalytic
  let p := ofScalars ℝ (fun n => (a n:ℝ))
  have pR : p.radius = R := hR
  have Hp : 0 < p.radius := by rw [pR]; exact_mod_cast hRPos
  obtain ⟨e,he0,he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min (show (0:ℝ≥0∞)<R by exact_mod_cast hRPos)
      (lt_min (show (0:ℝ≥0∞)<η by exact_mod_cast hη) hq.r_pos))
  have heR : e < R := by exact_mod_cast (lt_min_iff.mp he).1
  have heη : e < η := by exact_mod_cast (lt_min_iff.mp (lt_min_iff.mp he).2).1
  have her : (e:ℝ≥0∞)<r := (lt_min_iff.mp (lt_min_iff.mp he).2).2
  let δ : ℝ≥0 := e/4
  let v : ℝ≥0 := δ+δ
  let u : ℝ≥0 := R-δ
  have heP : 0 < e := by exact_mod_cast he0
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδe : δ < e := by
    change e/4 < e
    exact (div_lt_iff₀ (by norm_num : (0:ℝ≥0)<4)).mpr (by nlinarith)
  have hδR : δ < R := hδe.trans heR
  have hδη : (δ:ℝ) < η := by exact_mod_cast hδe.trans heη
  have hU1 : (u:ℝ) = (R:ℝ)-(δ:ℝ) := NNReal.coe_sub hδR.le
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  have hδR' : (δ:ℝ) < R := by exact_mod_cast hδR
  have hu0 : (0:ℝ) < u := by linarith
  have huR : (u:ℝ) < R := by linarith
  have hu : (u:ℝ≥0∞)<p.radius := by rw [pR]; exact_mod_cast huR
  have hVel : (v+δ:ℝ≥0)<e := by
    have H : (0:ℝ)<e := by exact_mod_cast heP
    change e/4+e/4+e/4<e
    exact_mod_cast (show (e:ℝ)/4+(e:ℝ)/4+(e:ℝ)/4<(e:ℝ) by linarith)
  have hvd : (v:ℝ≥0∞)+(δ:ℝ≥0∞)<r := by
    rw [← ENNReal.coe_add]
    exact (ENNReal.coe_lt_coe.mpr hVel).trans her
  have normδ : ‖(δ:ℝ)‖₊ = δ := by simp
  have Hnear : (‖-(δ:ℝ)‖₊:ℝ≥0∞)<r := by
    simpa only [nnnorm_neg,normδ] using
      (le_add_left (show (δ:ℝ≥0∞) ≤ δ from le_rfl)).trans_lt hvd
  have Hnew := hq.changeOrigin Hnear
  have Ecenter : (R:ℝ)+ -(δ:ℝ) = (u:ℝ) := by linarith
  rw [Ecenter] at Hnew
  have hOld := (p.hasFPowerSeriesOnBall Hp).changeOrigin
    (show (‖(u:ℝ)‖₊:ℝ≥0∞) < p.radius by simpa using hu)
  rw [zero_add] at hOld
  have hAgreeStart : (R:ℝ)-η < u := by linarith
  have hEq : p.sum =ᶠ[𝓝 (u:ℝ)] f := by
    filter_upwards [Ioo_mem_nhds hAgreeStart huR] with t ht
    exact (hAgree t ht.1 ht.2).symm
  have Hseries := (hOld.hasFPowerSeriesAt.congr hEq).eq_formalMultilinearSeries
    Hnew.hasFPowerSeriesAt
  have hB : (v:ℝ≥0∞) < (p.changeOrigin (u:ℝ)).radius := by
    rw [Hseries]
    apply lt_of_lt_of_le _ Hnew.r_le
    simp only [nnnorm_neg,normδ]
    rwa [lt_tsub_iff_right]
  have Hlast := real_translation_no_extra_radius a u v hu hB
  have Hmore : (R:ℝ≥0∞)<((u+v:ℝ≥0):ℝ≥0∞) := by
    apply ENNReal.coe_lt_coe.mpr
    change R < (R-δ)+(δ+δ)
    exact_mod_cast (show (R:ℝ) < ((R-δ:ℝ≥0):ℝ)+((δ+δ:ℝ≥0):ℝ) by
      rw [NNReal.coe_sub hδR.le,NNReal.coe_add]
      linarith)
  rw [pR] at Hlast
  exact (not_le_of_gt Hmore) Hlast

#print axioms real_pringsheim_no_local_extension
end KiwiLean.Wave5_6
