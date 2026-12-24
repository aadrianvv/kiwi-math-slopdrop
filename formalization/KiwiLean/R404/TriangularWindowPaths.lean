import KiwiLean.R404.TriangularPositiveProfile

/-! Literal near-critical paths with arbitrary limiting parameter, and
an extension of any strictly increasing scale sequence to such a path. -/

noncomputable section

open Set Filter Function
open scoped Topology

namespace KiwiLean.R404.Triangular

def nearCriticalProbability (lam R : ℝ) : Set.Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 (1/2+lam*R^(-(3/4:ℝ)))),
   le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩

theorem nearCriticalProbability_eq {lam R : ℝ} (h : 1/2+lam*R^(-(3/4:ℝ)) ∈ Icc (0:ℝ) 1) :
    (nearCriticalProbability lam R : ℝ) = 1/2+lam*R^(-(3/4:ℝ)) := by
  show max 0 (min 1 (1/2+lam*R^(-(3/4:ℝ)))) = _
  rw [min_eq_right h.2,max_eq_right h.1]

def nearCriticalPath {lam : ℝ} (par : ℝ → ℝ) (h : Tendsto par atTop (𝓝 lam)) :
    NearCriticalSpatialPath lam where
  p R := nearCriticalProbability (par R) R
  parameter := par
  parameter_limit := h
  parameter_eq := by
    have H := h.mul (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4))
    have L : Tendsto (fun R : ℝ => 1/2+par R*R^(-(3/4:ℝ))) atTop (𝓝 (1/2)) := by
      simpa only [mul_zero,add_zero] using H.const_add (1/2)
    filter_upwards [L.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1))]
      with R hR
    exact nearCriticalProbability_eq (Ioo_subset_Icc_self hR)

def constantNearCriticalPath (lam : ℝ) : NearCriticalSpatialPath lam :=
  nearCriticalPath (fun _ => lam) tendsto_const_nhds

theorem exists_nearCriticalPath_of_strictMono_sequence {r l : ℕ → ℝ} {lam : ℝ}
    (hr : StrictMono r) (hl : Tendsto l atTop (𝓝 lam)) :
    ∃ P : NearCriticalSpatialPath lam, ∀ n, P.p (r n) = nearCriticalProbability (l n) (r n) := by
  classical
  let par (R : ℝ) := if h : R ∈ range r then l h.choose else lam
  have he (n : ℕ) : par (r n) = l n := by
    have h : r n ∈ range r := mem_range_self n
    rw [show par (r n) = l h.choose from dite_eq_left h,
      hr.injective h.choose_spec]
  have hPar : Tendsto par atTop (𝓝 lam) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨r N,fun R hR => ?_⟩
    by_cases h : R ∈ range r
    · obtain ⟨n,rfl⟩ := h
      rw [he n]
      exact hN n (hr.le_iff_le.mp hR)
    · rw [show par R = lam from dite_eq_right h,dist_self]
      exact hε
  refine ⟨nearCriticalPath par hPar,fun n => ?_⟩
  change nearCriticalProbability (par (r n)) (r n) = nearCriticalProbability (l n) (r n)
  rw [he n]

#print axioms exists_nearCriticalPath_of_strictMono_sequence

end KiwiLean.R404.Triangular

