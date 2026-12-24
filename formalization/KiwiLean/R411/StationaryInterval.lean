import KiwiLean.R411.IntervalNormalization

/-! # The finite interval normalization for the stationary comparison

A single half-line witness dominates each stationary competitor past
the cutoff. The node estimate is formulated on the standard interval,
before the translation and reflection used to take a local window.
-/
noncomputable section
namespace KiwiLean.R411
open NearLarge Central Set Polynomial Polynomial.Chebyshev
open Spline (D D_eval)

def NodalComparison (n k : ℕ) :=
  ∀ g : ℝ → ℝ, IntervalAdmissible n (-1) 1 g →
  ∀ x ∈ Icc (-1:ℝ) 1, x = 1 ∨ (derivative^[k+1] (T ℝ n)).eval x = 0 →
    |iteratedDeriv k g x| ≤ |(derivative^[k] (T ℝ n)).eval x|

variable {n k : ℕ} {a b c t : ℝ} {F : ℝ → ℝ}

theorem sectionJet_nodes (hk : k < n) (nodes : NodalComparison n k)
    (hf : IntervalAdmissible n a b F) (hl : a ≤ c) (hu : c+2 ≤ b) :
    |sectionJet n k F c 0| ≤ 1 ∧
    ∀ t ∈ Icc 0 (2*scale n k), normalizedQ n k t = 0 →
      |sectionJet n k F c t| ≤ |normalizedV n k t| := by
  have hn : 0 < n := by omega
  have hb := scale_pos hk
  have hd : 0 < D n k := by unfold D; positivity
  have hd' : 0 < D n (k+1) := by unfold D; positivity
  have hv := nodes _ (hf.local hl hu)
  have he (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1)
      (hz : x = 1 ∨ (derivative^[k+1] (T ℝ n)).eval x = 0) :
      |iteratedDeriv k F (c+1-x)| ≤ |(derivative^[k] (T ℝ n)).eval x| := by
    have hh := hv x hx hz
    rwa [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
  constructor
  · have hh := he 1 ⟨by norm_num,le_rfl⟩ (Or.inl rfl)
    rw [add_sub_cancel_right,D_eval hn hk.le,abs_of_pos hd] at hh
    rwa [sectionJet,zero_div,add_zero,abs_div,abs_of_pos hd,div_le_one hd]
  intro s hs hq
  have hc : coord (scale n k) s ∈ Icc (-1:ℝ) 1 := by
    unfold coord
    exact ⟨by linarith [(div_le_iff₀ hb).mpr hs.2],sub_le_self _ (div_nonneg hs.1 hb.le)⟩
  have hh := he _ hc (Or.inr ((div_eq_zero_iff.mp hq).resolve_right hd'.ne'))
  rw [show c+1-coord (scale n k) s = c+s/scale n k by unfold coord; ring] at hh
  rw [sectionJet,normalizedV,abs_div,abs_div]
  exact div_le_div_of_nonneg_right hh (abs_nonneg _)

theorem cutoffTime_le (hk : k < n) : cutoffTime n k ≤ scale n k := by
  have hn : 0 < n := by omega
  have hp := scale_pos hk
  have hx : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
  have hh : ((k:ℝ)/n)^2 ≤ 1 := by nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
  rw [cutoffTime]
  split
  · exact mul_le_of_le_one_right hp.le (by unfold cutoff; linarith)
  · exact mul_le_of_le_one_right hp.le (by unfold NearMiddle.d; linarith)

theorem stationary_interval_of_nodal (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (nodes : NodalComparison n k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
    ∀ (L d : ℝ) (F : ℝ → ℝ), 2 ≤ L → 0 < d → d ≤ L/2 →
      cutoffTime n k ≤ scale n k*d → IntervalAdmissible n 0 L F →
      iteratedDeriv (k+1) F d = 0 → |iteratedDeriv k F d| < |iteratedDeriv k f 0| := by
  obtain ⟨f,hf,hs⟩ := stationary_nodal hk hr range
  refine ⟨f,hf,?_⟩
  intro L d F hL hd hL' hcut hF hstat
  let c := max 0 (d-1)
  let t := scale n k * min d 1
  have hk' : k < n := by omega
  have hn : 0 < n := by omega
  have hb := scale_pos hk'
  have hc : 0 ≤ c := le_max_left _ _
  have hu : c+2 ≤ L := by
    unfold c
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  have ht : t ∈ Icc (cutoffTime n k) (scale n k) := by
    unfold t
    rw [mul_min_of_nonneg _ _ hb.le,mul_one]
    exact ⟨le_min hcut (cutoffTime_le hk'),min_le_right _ _⟩
  have he : c+t/scale n k = d := by
    unfold c t
    rw [mul_div_cancel_left₀ _ hb.ne']
    rcases le_total d 1 with h|h
    · rw [min_eq_left h,max_eq_left (by linarith),zero_add]
    · rw [min_eq_right h,max_eq_right (by linarith),sub_add_cancel]
  have hnode := sectionJet_nodes hk' nodes hF hc hu
  have hh := hs _ (sectionJet_smooth hk' hF.1 c) (sectionJet_lip hk' hF hc hu)
    hnode.1 hnode.2 t ht (by unfold t; positivity)
    (sectionJet_stationary (by omega) hF.1 he hstat)
  have hD : 0 < D n k := by unfold D; positivity
  rw [sectionJet,he,abs_div,abs_of_pos hD,endpointRatio,Spline.chebyshev_endpoint hn hk'.le] at hh
  exact (div_lt_div_iff_of_pos_right hD).mp hh

#print axioms stationary_interval_of_nodal
end KiwiLean.R411
