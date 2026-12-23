import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The exact clipped spatial percolation bias, with no scaling-limit theory import. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace KiwiLean.R404.Triangular
def nearCriticalProbability (lam R : ℝ) : Set.Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 (1/2+lam*R^(-(3/4:ℝ)))),
   le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩

theorem nearCriticalProbability_eq {lam R : ℝ} (h : 1/2+lam*R^(-(3/4:ℝ)) ∈ Icc (0:ℝ) 1) :
    (nearCriticalProbability lam R : ℝ) = 1/2+lam*R^(-(3/4:ℝ)) := by
  show max 0 (min 1 (1/2+lam*R^(-(3/4:ℝ)))) = _
  rw [min_eq_right h.2,max_eq_right h.1]

theorem nearCriticalProbability_eventually_eq (x:ℝ) :
    ∀ᶠ R:ℝ in atTop, (nearCriticalProbability x R:ℝ)=1/2+x*R^(-(3/4:ℝ)) := by
  have H := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul x
  have U : Tendsto (fun R:ℝ => 1/2+x*R^(-(3/4:ℝ))) atTop (𝓝 (1/2)) := by
    simpa only [mul_zero,add_zero] using H.const_add (1/2)
  filter_upwards [U.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1))] with R inside
  exact nearCriticalProbability_eq (Ioo_subset_Icc_self inside)
#print axioms nearCriticalProbability_eventually_eq
end KiwiLean.R404.Triangular
