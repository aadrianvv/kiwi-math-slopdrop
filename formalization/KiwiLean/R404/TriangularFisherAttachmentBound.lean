import KiwiLean.R404.TriangularShellAttachmentProbability
import KiwiLean.R404.ReservoirEnvelope
import KiwiLean.R404.TriangularOuterFaceBridge

/-! R404: quantitative FISHER (4) at the natural R/t scale, and
its exact handoff to the exterior reservoir partition's bad event.
Only the prescribed topology, BK, RSW and inner one-arm estimate
remain as inputs. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

def attachmentScale (s t : ℕ) : ℝ := (4*(s : ℝ))/(1920*(t : ℝ))

theorem attachmentScale_le_column_count {s t : ℕ} (ht : 0 < t) (C : StripColumns s t) :
    attachmentScale s t ≤ C.size := by
  apply (div_le_iff₀ (by positivity : 0 < 1920*(t : ℝ))).mpr
  have hh : (s : ℝ) ≤ (C.size : ℝ)*(480*(t : ℝ)) := by exact_mod_cast C.lower_count
  linarith

theorem measureReal_shellAttachmentBad_le_scale {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (hSides : CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hBlock : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : ∀ T : CrossingTrace s, (canonicalCrossing T).PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    (siteLaw p).real (shellAttachmentBad s t ((c₁*c₂*c₃/2)*attachmentScale s t)) ≤
      4 * (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
        (c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t))) := by
  have hC := attachmentScale_le_column_count Fact.out C
  have hCut : shellAttachmentBad s t ((c₁*c₂*c₃/2)*attachmentScale s t) ⊆
      shellAttachmentBad s t ((c₁*c₂*c₃/2)*(C.size : ℝ)) := by
    rintro ω ⟨hShell,hBad⟩
    exact ⟨hShell,hBad.trans (mul_le_mul_of_nonneg_left hC (by positivity))⟩
  refine ((measureReal_mono hCut).trans (measureReal_shellAttachmentBad_le hs ht hlarge C hSides p hBK
    hc₀ hc₀₁ hBlock h₁ h₂ h₃ henv hRSW)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) measureReal_nonneg)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc₀.le)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hC
    (mul_nonneg attachmentRate_pos.le (by positivity))))

theorem gridExploration_badEvent_subset_shellAttachmentBad {s t : ℕ} [Fact (0 < t)]
    (hR : 0 < 4*s)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (p : Set.Icc (0 : ℝ) 1) (cutoff : ℝ) :
    ((gridExploration hR henv).partition hR p).badEvent cutoff ⊆ shellAttachmentBad s t cutoff := by
  let X := gridExploration hR henv
  intro ω h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have hRec : ω ∈ X.record i.val := hi
  refine ⟨X.shell_of_mem hR hRec,?_⟩
  change gridActualCount (R := 4*s) (t := t) ω ≤ cutoff
  rw [gridActualCount_eq_record_count hR henv hRec]
  exact i.property.le

/-- FISHER (4) on the literal grid exterior exploration. The
macroscopic attachment threshold and decay exponent each have a
fixed nonzero coefficient at scale R/t when the RSW inputs are
positive; the factor R^(-5/48) is the explicit one-arm input. -/
theorem measureReal_grid_badEvent_le_FISHER4 {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (hSides : CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {A c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hBlock : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hOneArm : (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) ≤ A * (4*(s : ℝ)) ^ (-armExponent))
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : ∀ T : CrossingTrace s, (canonicalCrossing T).PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    let hR : 0 < 4*s := by omega
    let X := gridExploration hR henv
    (siteLaw p).real ((X.partition hR p).badEvent ((c₁*c₂*c₃/2)*attachmentScale s t)) ≤
      (4*A*c₀⁻¹) * (4*(s : ℝ)) ^ (-armExponent) *
        Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t)) := by
  dsimp only
  refine ((measureReal_mono (gridExploration_badEvent_subset_shellAttachmentBad (by omega) henv p _)).trans
    (measureReal_shellAttachmentBad_le_scale hs ht hlarge C hSides p hBK hc₀ hc₀₁ hBlock h₁ h₂ h₃ henv hRSW)).trans ?_
  calc
    _ ≤ 4 * (A * (4*(s : ℝ)) ^ (-armExponent)) *
          (c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOneArm (by norm_num)) (by positivity)
    _ = _ := by ring

#print axioms measureReal_shellAttachmentBad_le_scale
#print axioms measureReal_grid_badEvent_le_FISHER4

end KiwiLean.R404.Triangular
