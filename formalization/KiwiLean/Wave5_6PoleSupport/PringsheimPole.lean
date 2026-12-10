module

public import KiwiLean.Wave5_6PoleSupport.RealPringsheim
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter FormalMultilinearSeries
namespace KiwiLean.Wave5_6

theorem real_trace_analytic {g : ℂ → ℂ} {R : ℝ} (h : AnalyticAt ℂ g (R:ℂ)) :
    AnalyticAt ℝ (fun t : ℝ => (g (t:ℂ)).re) R := by
  have H := h.restrictScalars (𝕜 := ℝ)
  exact (Complex.reCLM.analyticAt _).comp (H.comp (Complex.ofRealCLM.analyticAt R))

/-- If the nonnegative series has a meromorphic continuation across
the positive radius, that continuation has a pole there. The value
chosen at the point itself is immaterial. -/
theorem meromorphic_pringsheim_pole (a : ℕ → ℝ≥0) (R : ℝ≥0)
    (hR : (ofScalars ℝ (fun n => (a n:ℝ))).radius = R) (hRPos : 0 < R)
    (F : ℂ → ℂ) (hF : MeromorphicAt F ((R:ℝ):ℂ))
    (hAgree : ∀ t : ℝ, 0 < t → t < R →
      (F (t:ℂ)).re = (ofScalars ℝ (fun n => (a n:ℝ))).sum t) :
    meromorphicOrderAt F ((R:ℝ):ℂ) < 0 := by
  by_contra! hOrd
  obtain ⟨G,hG,hFG⟩ := hF.meromorphicOrderAt_nonneg_iff.mp hOrd
  change ∀ᶠ z in 𝓝[≠] ((R:ℝ):ℂ), F z = G z at hFG
  rw [eventually_nhdsWithin_iff] at hFG
  obtain ⟨ε,hε,hEq⟩ := Metric.eventually_nhds_iff.mp hFG
  let η : ℝ≥0 := min R ε.toNNReal
  have hη : 0 < η := lt_min hRPos (Real.toNNReal_pos.mpr hε)
  have hηR : (η:ℝ) ≤ R := by exact_mod_cast min_le_left R ε.toNNReal
  have hηε : (η:ℝ) ≤ ε := by
    have H : (η:ℝ) ≤ (ε.toNNReal:ℝ) := by exact_mod_cast min_le_right R ε.toNNReal
    rwa [Real.coe_toNNReal _ hε.le] at H
  apply real_pringsheim_no_local_extension a R hR hRPos (fun t => (G (t:ℂ)).re) η hη _
    (real_trace_analytic hG)
  intro t htA htB
  have hDist : dist (t:ℂ) ((R:ℝ):ℂ) < ε := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr htB)]
    linarith
  have hn : (t:ℂ) ∉ ({((R:ℝ):ℂ)} : Set ℂ) := by simpa using htB.ne
  rw [← hEq hDist hn]
  exact hAgree t (by linarith) htB

#print axioms meromorphic_pringsheim_pole
end KiwiLean.Wave5_6
