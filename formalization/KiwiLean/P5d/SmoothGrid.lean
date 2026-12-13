import KiwiLean.P5d.RelaxedGrid
import KiwiLean.P5d.GainAssembly

/-! The grid comparison with smoothSlack of order k²⁴ in the original walk
coordinates. The scale of the window and the number of grid levels
are decoupled to accommodate smoothing noise on raw Haar coefficients. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Gain Finset
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d m k : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.gap_le_cell (hB : BrownianMesh X (P : Measure Ω) B)
    {g : ℝ} (hg : 0 ≤ g) (m : ℕ) : gapMean B m g ≤ cellMean (m+1) B := by
  apply integral_mono ((gap_wordScore g d).integrable
      (hB.grid_iid (Nat.succ_pos m)).measurable (m+1))
    (count_integrable _ (count_le _) (fun j ↦ (count_closed _ j).measurableSet))
  intro f
  apply Nat.cast_le.mpr
  obtain ⟨s,hs,hc,he⟩ := chain_attained (GapStep g) (m+1)
    (walk (gridWord (Nat.succ_pos m) f))
  have hmem (i : ℕ) (hi : i ∈ s) : i < m+1 := mem_range.mp (hs hi)
  refine he.symm.trans_le (le_optimum hs (show Hits (m+1) f s from
    ⟨boundary (m+1),?_,?_⟩))
  · intro i hi
    have hh := blockTime_cell (Nat.succ_pos m) ⟨i,hmem i hi⟩ 0
    rw [blockTime_zero] at hh
    exact hh
  · intro i hi j hj hij r
    have hh := hc i hi j hj hij r
    rw [grid_walk _ _ (hmem i hi).le,grid_walk _ _ (hmem j hj).le,
      Pi.sub_apply,Pi.sub_apply] at hh
    change starts (m+1) f i r ≤ starts (m+1) f j r
    linarith only [hh,hg]

def smoothSlack (m k : ℕ) := noise (m+1:ℕ) (k^24:ℕ)

private theorem bill {U : VectorD d →L[ℝ] ℝ} {C : ℝ}
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hu : GaussianLine (unitLaw B) U)
    (hr : Ready d (traceVariance X (P : Measure Ω)) (variance U (unitLaw B)) C (m+1) (k^24))
    (hm : m+1 = 2^k)
    (hb : ∀ e f : ℝ, 0 ≤ e →
      e ≤ (2^k:ℝ)*(d*(2*exp (traceVariance X (P : Measure Ω)/2-6*k))) →
      f ≤ clipCost (unitLaw B) U * exp (-6*k) →
      ((2^k:ℝ)*f + 2*e + (2^k:ℝ)*(1/2:ℝ)^(4*k))*(2^k:ℝ) ≤ 1 ∧
      2*e + (2^k:ℝ)*(3/4:ℝ)^(4*k) < 1/8) :
    let e := (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m (smoothSlack m k))
    let f := ((unitLaw B).map (shear (shift (k^24:ℕ)))).real (clip U (threshold (k^24:ℕ)))ᶜ
    (((m:ℝ)+1)*f + 2*e + ((m:ℝ)+1)*(1/2:ℝ)^(4*k))*((m:ℝ)+1) ≤ 1 := by
  have hp := hr.pos
  have hs : 0 < shift (k^24:ℕ) := by unfold shift; positivity
  have ha : 0 < smoothSlack m k := by unfold smoothSlack noise; positivity
  have he := hB.endpoint_tail m ha
  have hm' : (m:ℝ)+1 = 2^k := by exact_mod_cast hm
  have hn : Real.sqrt (m+1:ℕ) * smoothSlack m k / 2 = 6*((k^24:ℕ):ℝ) := by
    unfold smoothSlack noise
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  rw [hn,hm'] at he
  have hf := hu.mass (T := threshold (k^24:ℕ)) hB.unit_centered hs.le hr.small hr.product
  rw [show -(threshold (k^24:ℕ))/2 = -6*((k^24:ℕ):ℝ) by unfold threshold; ring] at hf
  have hk : (k:ℝ) ≤ ((k^24:ℕ):ℝ) := by exact_mod_cast (Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) k)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hk
        (by norm_num : (0:ℝ) ≤ 6)) _)) (by norm_num : (0:ℝ) ≤ 2))
        (Nat.cast_nonneg d)) (by positivity))
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -6*((k^24:ℕ):ℝ) ≤ -6*k by linarith only [hk])) (by unfold clipCost; positivity))
  have hh := (hb _ _ measureReal_nonneg he' hf').1
  rw [← hm'] at hh
  exact hh

set_option maxHeartbeats 1200000 in
theorem WalkIID.smooth_grid (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, m+1 = 2^k ∧
      a B k ≤ 9*(k:ℝ)^313*gapMean B m (14*smoothSlack m k) ∧
      gapMean B m (-(6*smoothSlack m k)) ≤ 9*(k:ℝ)^313*a B k := by
  have hfull := hB.unit_full hf
  obtain ⟨U,hu⟩ := hB.unit_centered.line hfull (by omega)
  have hv : 0 < variance U (unitLaw B) := by
    apply hfull
    intro hz
    have hh := hu.unit
    rw [hz] at hh
    exact zero_ne_one (show (0:ℝ) = 1 from hh)
  obtain ⟨C,hC,hret⟩ := hB.return_bound hf hd
  have ht : Tendsto (fun k : ℕ ↦ k^24) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) k) tendsto_id
  filter_upwards [ht.eventually (ready d (traceVariance X (P : Measure Ω)) _ C hv),
    errors (clipCost (unitLaw B) U) (traceVariance X (P : Measure Ω)) d,
    eventually_gt_atTop 0] with k hr hb hp
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m+1 = 2^k :=
    ⟨2^k-1,Nat.sub_add_cancel (show 0 < (2:ℕ)^k by positivity)⟩
  specialize hr (m+1) (Nat.succ_pos m)
  let q := k^24
  let D := radius d (m+1:ℕ) q
  have hk : (k:ℝ) ≤ q := by exact_mod_cast (Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) k)
  have hs : 0 < shift q := by unfold shift q; positivity
  have ha : 0 < smoothSlack m k := by unfold smoothSlack noise; positivity
  have hd' : 0 ≤ D := by unfold D radius radiusConst; positivity
  have hc : 2*traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*(smoothSlack m k)^2 := by
    rw [← Nat.cast_succ]
    exact hr.variance
  have hh : 2 * returnMass (m+1) (2*D) (gridWord (Nat.succ_pos m))
      (B : Measure (WalkPath d)) ≤ ((q^13:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (hret k (Nat.succ_pos m) hm (2*D)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ hr.mass)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hk (by positivity))) (by norm_num)
  have hcost : ((k:ℝ)+1)*(1-(keep q:ℝ)) ≤ 1/2 := by
    have hlt : (keep q:ℝ) < 1 := by exact_mod_cast hr.reject
    exact (mul_le_mul_of_nonneg_right (add_le_add hk le_rfl)
      (sub_nonneg.mpr hlt.le)).trans hr.cost
  have hb' := bill hB hu hr hm hb
  have hdom := hu.domination hB.unit_centered hfull hs.le hr.density
  have hlo := h.gap_comparison hB (measurable_clip _ _) hr.reject hdom hcost hm
    (by unfold q; positivity : 0 < q^13) ha hs hd' hc hr.gap hh (4*k)
  have hhi := hB.relaxed_comparison (measurable_clip _ _) hr.reject hdom hcost hm
    (by unfold q; positivity : 0 < q^13) ha hs hd' hr.gap hh (4*k)
  have he : a B k = cellMean (m+1) B := by rw [a,hm]
  have low : a B k ≤ 2*((4*k*q^13:ℕ):ℝ)*gapMean B m (14*smoothSlack m k) + 1 := by
    rw [he]
    exact hlo.trans (add_le_add le_rfl hb')
  have high : gapMean B m (-(6*smoothSlack m k)) ≤
      2*((4*k*q^13:ℕ):ℝ)*gapMean B m (14*smoothSlack m k) + 1 := by
    refine hhi.trans (add_le_add le_rfl (le_trans ?_ hb'))
    exact mul_le_mul_of_nonneg_right (add_le_add
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) measureReal_nonneg)) le_rfl) (by positivity)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hp
  have hx := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 313) hk')
    (hB.gap_mean_pos m (14*smoothSlack m k))
  have hz : 2*((4*k*q^13:ℕ):ℝ)*gapMean B m (14*smoothSlack m k) + 1 ≤
      9*(k:ℝ)^313*gapMean B m (14*smoothSlack m k) := by
    unfold q
    push_cast
    linarith only [hx]
  refine ⟨m,hm,low.trans hz,(high.trans hz).trans ?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left (hB.gap_le_cell (by positivity) _) (by positivity)

#print axioms BrownianMesh.gap_le_cell
#print axioms WalkIID.smooth_grid
end
end KiwiLean.P5d
