module

public import KiwiLean.R400.FixedCriticalWeightBridge
public import KiwiLean.R400.FixedCriticalPhase
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Fixed-count Goldberg, critical-point exclusion once (6) is available

The moment identity removes the cyclic trigonometric sign check:
at a mark u with weight w, w P′(u) = −u(S−u). The corresponding
residue yields exp(L(u)) w = u times a near-one correction. A
unit-phase chord estimate gives the contradiction with |L′|≤0.97;
the actual analytic estimate (6), and the minimizer variation
supplying stationarity, are explicit inputs.
-/

namespace KiwiLean.R400.FixedCriticalExclusion

open Set Metric
open FixedCriticalLocalization FixedCriticalWeightBridge FixedCriticalPhase
noncomputable section

/-- Exact residue numerator at one of the three unit marks. -/
private theorem residue_product {u v w α β γ : ℂ}
    (uNZ : u ≠ 0) (vNZ : v ≠ 0) (wNZ : w ≠ 0) (mass : α+β+γ = 1)
    (moment : α*u+β*v+γ*w = 0) (reciprocal : α/u+β/v+γ/w = 0) :
    α*((u-v)*(u-w)) = -u*(v+w) := by
  have cross : α*(v*w) + u*(β*w+γ*v) = 0 := by
    calc
      _ = u*((α/u+β/v+γ/w)*(v*w)) := by
        field_simp [uNZ, vNZ, wNZ]
        ring
      _ = _ := by rw [reciprocal, zero_mul, mul_zero]
  linear_combination cross + u*moment - u*(v+w)*mass

theorem weighted_residue_products (m : UnitMarks) {aw bw cw : ℝ}
    (mass : aw+bw+cw = 1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c = 0) :
    (bw:ℂ)*((m.b-m.a)*(m.b-m.c)) = -m.b*(m.centerSum-m.b) ∧
      (cw:ℂ)*((m.c-m.a)*(m.c-m.b)) = -m.c*(m.centerSum-m.c) := by
  have an : m.a ≠ 0 := norm_pos_iff.mp (by rw [m.normA]; norm_num)
  have bn : m.b ≠ 0 := norm_pos_iff.mp (by rw [m.normB]; norm_num)
  have cn : m.c ≠ 0 := norm_pos_iff.mp (by rw [m.normC]; norm_num)
  have cr : (aw:ℂ)+(bw:ℂ)+(cw:ℂ) = 1 := by exact_mod_cast mass
  have ri := reciprocal_balance m balance
  constructor
  · rw [show m.centerSum-m.b = m.a+m.c by unfold UnitMarks.centerSum; ring]
    exact residue_product (u := m.b) (v := m.a) (w := m.c)
      (α := (bw:ℂ)) (β := (aw:ℂ)) (γ := (cw:ℂ)) bn an cn (by linear_combination cr)
      (by linear_combination balance) (by linear_combination ri)
  · rw [show m.centerSum-m.c = m.a+m.b by unfold UnitMarks.centerSum; ring]
    exact residue_product (u := m.c) (v := m.a) (w := m.b)
      (α := (cw:ℂ)) (β := (aw:ℂ)) (γ := (bw:ℂ)) cn an bn (by linear_combination cr)
      (by linear_combination balance) (by linear_combination ri)

def markCorrection (eps x v w : ℂ) : ℂ := 1-eps*(x-v)*(x-w)

private theorem normalized_residue {u v w x S eps L : ℂ} {weight : ℝ}
    (xeq : x-S = eps*(x-u)*(x-v)*(x-w))
    (weighted : (weight:ℂ)*((u-v)*(u-w)) = -u*(S-u))
    (xNZ : u-x ≠ 0)
    (residue : Complex.exp L * (u-x) = (u-v)*(u-w)) :
    Complex.exp L * (weight:ℂ) = u * markCorrection eps x v w := by
  have sf : (x-u)*markCorrection eps x v w = S-u := by
    unfold markCorrection
    linear_combination xeq
  apply mul_right_cancel₀ xNZ
  linear_combination (weight:ℂ)*residue + weighted + u*sf

theorem critical_residue_corrections (m : UnitMarks) {aw bw cw : ℝ}
    (mass : aw+bw+cw = 1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c = 0)
    (abNe : m.a ≠ m.b) (acNe : m.a ≠ m.c) (bcNe : m.b ≠ m.c)
    {x eps ℓb ℓc : ℂ} (xeq : x-m.centerSum = eps*m.cubic x)
    (resB : Complex.exp ℓb * (m.b-x) = (m.b-m.a)*(m.b-m.c))
    (resC : Complex.exp ℓc * (m.c-x) = (m.c-m.a)*(m.c-m.b)) :
    Complex.exp ℓb * (bw:ℂ) = m.b*markCorrection eps x m.a m.c ∧
      Complex.exp ℓc * (cw:ℂ) = m.c*markCorrection eps x m.a m.b := by
  obtain ⟨wb, wc⟩ := weighted_residue_products m mass balance
  have bn : m.b-x ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at resB
    exact (mul_ne_zero (sub_ne_zero.mpr abNe.symm) (sub_ne_zero.mpr bcNe)) resB.symm
  have cn : m.c-x ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at resC
    exact (mul_ne_zero (sub_ne_zero.mpr acNe.symm) (sub_ne_zero.mpr bcNe.symm)) resC.symm
  unfold UnitMarks.cubic at xeq
  exact ⟨normalized_residue (S := m.centerSum) (by linear_combination xeq) wb bn resB,
    normalized_residue (S := m.centerSum) (by linear_combination xeq) wc cn resC⟩

private theorem norm_sub_mark_le_three {x u : ℂ} (inside : ‖x‖ ≤ 2) (unit : ‖u‖=1) :
    ‖x-u‖ ≤ 3 := (norm_sub_le x u).trans (by linarith)

theorem correction_deviation {eps x v w : ℂ} (inside : ‖x‖ ≤ 2)
    (small : ‖eps‖ ≤ 1/1000000) (vUnit : ‖v‖=1) (wUnit : ‖w‖=1) :
    ‖markCorrection eps x v w - 1‖ ≤ 9/1000000 := by
  have vCap := norm_sub_mark_le_three inside vUnit
  have wCap := norm_sub_mark_le_three inside wUnit
  rw [show markCorrection eps x v w - 1 = -(eps*(x-v)*(x-w)) by unfold markCorrection; ring,
    norm_neg, norm_mul, norm_mul]
  calc
    _ ≤ (1/1000000:ℝ)*3*3 := by gcongr
    _ = _ := by norm_num

private theorem correction_difference {eps x u v w : ℂ} (inside : ‖x‖ ≤ 2)
    (small : ‖eps‖ ≤ 1/1000000) (unit : ‖u‖=1) :
    ‖markCorrection eps x u w - markCorrection eps x u v‖ ≤ (3/1000000)*‖v-w‖ := by
  have uCap := norm_sub_mark_le_three inside unit
  rw [show markCorrection eps x u w - markCorrection eps x u v = eps*(x-u)*(w-v) by
    unfold markCorrection; ring, norm_mul, norm_mul, norm_sub_rev w v]
  calc
    _ ≤ (1/1000000:ℝ)*3*‖v-w‖ := by gcongr
    _ = _ := by ring

private theorem deviation_norm_lower {z : ℂ} (small : ‖z-1‖ ≤ 9/1000000) :
    1-9/1000000 ≤ ‖z‖ := by
  have bound := norm_add_le ((1:ℂ)-z) z
  rw [sub_add_cancel, norm_one, norm_sub_rev 1 z] at bound
  linarith

private theorem weight_le_half {u v w : ℂ} {α β γ : ℝ}
    (uUnit : ‖u‖=1) (vUnit : ‖v‖=1) (wUnit : ‖w‖=1)
    (a0 : 0 ≤ α) (b0 : 0 ≤ β) (c0 : 0 ≤ γ) (mass : α+β+γ = 1)
    (moment : (α:ℂ)*u+(β:ℂ)*v+(γ:ℂ)*w = 0) : α ≤ 1/2 := by
  have eq : (α:ℂ)*u = -((β:ℂ)*v+(γ:ℂ)*w) := by linear_combination moment
  have norms := congrArg (fun z : ℂ => ‖z‖) eq
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a0,
    uUnit, mul_one] at norms
  have bound : ‖(β:ℂ)*v+(γ:ℂ)*w‖ ≤ β+γ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b0,
      abs_of_nonneg c0, vUnit, wUnit, mul_one] using norm_add_le ((β:ℂ)*v) ((γ:ℂ)*w)
  linarith

/-- The exact small loss still leaves the required 0.69 real
logarithm margin at a marked point. -/
theorem re_large_of_corrected_residue {v ell corr : ℂ} {weight : ℝ}
    (unit : ‖v‖=1) (pos : 0 < weight) (half : weight ≤ 1/2)
    (near : ‖corr-1‖ ≤ 9/1000000)
    (residue : Complex.exp ell*(weight:ℂ)=v*corr) : 69/100 < ell.re := by
  have eq := congrArg (fun z : ℂ => ‖z‖) residue
  simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pos, unit, one_mul] at eq
  have low := deviation_norm_lower near
  have expLow : 2*(1-9/1000000) ≤ Real.exp ell.re := by
    have comp := mul_le_mul_of_nonneg_left half (Real.exp_pos ell.re).le
    linarith
  have lg : Real.log (2*(1-9/1000000)) ≤ ell.re := by
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0:ℝ) < 2*(1-9/1000000)) expLow
  have base : 69/100 < Real.log (2*(1-9/1000000)) := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    have loss := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1-9/1000000)
    have logTwo := Real.log_two_gt_d9
    norm_num at loss ⊢
    linarith
  exact base.trans_le lg

/-- Exact §4 contradiction after the (6) chord-Lipschitz estimate.
The normalization argument is branch independent. -/
theorem critical_phase_contradiction (m : UnitMarks) {bw cw : ℝ}
    (bp : 0 < bw) (cp : 0 < cw) (bcNe : m.b ≠ m.c)
    {x eps ℓb ℓc : ℂ} (inside : ‖x‖ ≤ 2) (small : ‖eps‖ ≤ 1/1000000)
    (resB : Complex.exp ℓb*(bw:ℂ) = m.b*markCorrection eps x m.a m.c)
    (resC : Complex.exp ℓc*(cw:ℂ) = m.c*markCorrection eps x m.a m.b)
    (case6Lipschitz : ‖ℓb-ℓc‖ ≤ (97/100)*‖m.b-m.c‖) : False := by
  let db := markCorrection eps x m.a m.c
  let dc := markCorrection eps x m.a m.b
  have lowB := deviation_norm_lower (correction_deviation inside small m.normA m.normC)
  have lowC := deviation_norm_lower (correction_deviation inside small m.normA m.normB)
  have bHalf : 1/2 ≤ ‖db‖ := by dsimp [db]; linarith
  have bNZ : db ≠ 0 := norm_pos_iff.mp (by linarith)
  have cNZ : dc ≠ 0 := norm_pos_iff.mp (by dsimp [dc]; linarith)
  have smallDiff : ‖db-dc‖ ≤ (3/1000000)*‖m.b-m.c‖ :=
    correction_difference inside small m.normA
  have phaseBound := mark_chord_le_of_phase m.normB m.normC bNZ cNZ bp cp resB resC
  have loss : 2*‖db-dc‖/‖db‖ ≤ (12/1000000)*‖m.b-m.c‖ := by
    apply (div_le_iff₀ (norm_pos_iff.mpr bNZ)).2
    calc
      _ ≤ 2*((3/1000000)*‖m.b-m.c‖) := mul_le_mul_of_nonneg_left smallDiff (by norm_num)
      _ = (12/1000000)*‖m.b-m.c‖*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bHalf (by positivity)
  have chordPos : 0 < ‖m.b-m.c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr bcNe)
  linarith

/-- Once the variational stationarity and actual residues hold, no
critical point survives the critical-case bound (6). The size
hypothesis needed to apply (6) is proved at b rather than assumed. -/
theorem no_critical_of_stationarity_and_bound6 (m : UnitMarks) {aw bw cw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw)
    (abNe : m.a ≠ m.b) (acNe : m.a ≠ m.c) (bcNe : m.b ≠ m.c)
    (mass : aw+bw+cw = 1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c = 0)
    {R : ℝ} (radius : 39 ≤ R) {x : ℂ} (inside : ‖x‖ < R) (poleFree : m.cubic x ≠ 0)
    (stationary : weightedQ m aw bw cw R x = 0) {L : ℂ → ℂ}
    (analytic : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (resB : Complex.exp (L m.b)*(m.b-x) = (m.b-m.a)*(m.b-m.c))
    (resC : Complex.exp (L m.c)*(m.c-x) = (m.c-m.a)*(m.c-m.b))
    (case6 : 69/100 ≤ (L m.b).re → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv L z‖ ≤ 97/100) :
    False := by
  have acute := centerSum_lt_one_of_positive_balance m ap bp cp abNe acNe bcNe balance
  obtain ⟨near, xeq, small, _⟩ := weightedQ_localization_and_simple
    m mass balance acute.le radius inside poleFree stationary
  obtain ⟨bResidue, cResidue⟩ := critical_residue_corrections m mass balance abNe acNe bcNe xeq resB resC
  have half : bw ≤ 1/2 := weight_le_half m.normB m.normA m.normC bp.le ap.le cp.le
    (by linarith) (by linear_combination balance)
  have large := re_large_of_corrected_residue m.normB bp half
    (correction_deviation near.le small.le m.normA m.normC) bResidue
  have lip : LipschitzOnWith (97/100) L (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => analytic z (by simpa only [mem_closedBall, dist_zero_right] using hz))
      (fun z hz => show ‖deriv L z‖ ≤ (97/100 : ℝ) from case6 large.le z
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
  have bball : m.b ∈ closedBall (0:ℂ) 1 := by simp [mem_closedBall, dist_zero_right, m.normB]
  have cball : m.c ∈ closedBall (0:ℂ) 1 := by simp [mem_closedBall, dist_zero_right, m.normC]
  have smallChord := lip.dist_le_mul m.b bball m.c cball
  rw [dist_eq_norm, dist_eq_norm] at smallChord
  exact critical_phase_contradiction m bp cp bcNe near.le small.le bResidue cResidue smallChord

end
end KiwiLean.R400.FixedCriticalExclusion
