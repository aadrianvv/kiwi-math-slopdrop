import KiwiLean.R552.TiltComparison

/-! # A one-sided variance bound from small discrepancy -/

set_option autoImplicit false

open Set Filter Finset Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

theorem tiltedVariance_le_half_forces_gap (p q : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a) {x : ℝ} (hx : 0 < x)
    (hD : ∀ y > 0, 0 ≤ logRateGap p q y)
    (hM : ∀ y > 0, tiltedMean p y ≤ tiltedMean q y)
    (hV : 0 ≤ tiltedVariance q x) (hV' : 0 ≤ tiltedVariance p x)
    (hsmall : tiltedVariance p x ≤ tiltedVariance q x/2) :
    tiltedVariance q x*(Real.log (4/3))^2/48 ≤ logRateGap p q x := by
  let a := Real.log (3*x/4)
  let b := Real.log x
  let m := (a+b)/2
  let f (z : ℝ) := logRateGap p q (Real.exp z)
  let g (z : ℝ) := tiltedMean q (Real.exp z)-tiltedMean p (Real.exp z)
  let g' (z : ℝ) := tiltedVariance q (Real.exp z)-tiltedVariance p (Real.exp z)
  let V := tiltedVariance q x
  have ha : Real.exp a = 3*x/4 := Real.exp_log (by positivity)
  have hb : Real.exp b = x := Real.exp_log hx
  have hab : a < b := Real.log_lt_log (by positivity) (by linarith only [hx])
  have ham : a < m := by dsimp [m]; linarith only [hab]
  have hmb : m < b := by dsimp [m]; linarith only [hab]
  have hf (z : ℝ) : HasDerivAt f (g z) z := logRateGap_hasDerivAt p q hp hq z
  have hg (z : ℝ) : HasDerivAt g (g' z) z := logRateGap_deriv_hasDerivAt p q hp hq z
  have hlow (z : ℝ) (hz : z ∈ Icc a b) : V/12 ≤ g' z := by
    let y := Real.exp z
    have hy : 0 < y := Real.exp_pos _
    have hyL : 3*x/4 ≤ y := by rw [← ha]; exact Real.exp_le_exp.mpr hz.1
    have hyU : y ≤ x := by rw [← hb]; exact Real.exp_le_exp.mpr hz.2
    have hL : (3/4:ℝ) ≤ y/x := (le_div_iff₀ hx).mpr (by linarith only [hyL])
    have hU : x/y ≤ (4/3:ℝ) := (div_le_iff₀ hy).mpr (by linarith only [hyL])
    have hQ : 3/4*V ≤ tiltedVariance q y :=
      (mul_le_mul_of_nonneg_right hL hV).trans (tiltedVariance_activity_bounds q hq hy hyU).1
    have hP : tiltedVariance p y ≤ 2/3*V := calc
      _ ≤ (x/y)*tiltedVariance p x := (tiltedVariance_activity_bounds p hp hy hyU).2
      _ ≤ (4/3:ℝ)*tiltedVariance p x := mul_le_mul_of_nonneg_right hU hV'
      _ ≤ (4/3:ℝ)*(V/2) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by ring
    change V/12 ≤ tiltedVariance q y-tiltedVariance p y
    linarith only [hP,hQ]
  have hgrowth (z : ℝ) (hz : z ∈ Ioo m b) : V/12*(z-a) ≤ g z := by
    have haz : a < z := ham.trans hz.1
    obtain ⟨w,hw,hW⟩ := exists_hasDerivAt_eq_slope g g' haz
      (fun w _ => (hg w).continuousAt.continuousWithinAt) (fun w _ => hg w)
    have h := hlow w ⟨hw.1.le,hw.2.le.trans hz.2.le⟩
    rw [hW,le_div_iff₀ (sub_pos.mpr haz)] at h
    have hga : 0 ≤ g a := sub_nonneg.mpr (hM _ (Real.exp_pos _))
    linarith only [h,hga]
  obtain ⟨z,hz,hZ⟩ := exists_hasDerivAt_eq_slope f g hmb
    (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
  have hz' : V/12*(m-a) ≤ g z :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.1.le a) (by positivity)).trans (hgrowth z hz)
  rw [hZ,le_div_iff₀ (sub_pos.mpr hmb)] at hz'
  have hfb : (V/12*(m-a))*(b-m) ≤ f b := by
    have h0 : 0 ≤ f m := hD _ (Real.exp_pos _)
    linarith only [hz',h0]
  have hd : b-a = Real.log (4/3) := by
    dsimp only [a,b]
    rw [← Real.log_div hx.ne' (by positivity : 3*x/4 ≠ 0)]
    congr 1
    field_simp [hx.ne']
  have hmm : (V/12*(m-a))*(b-m) = V*(b-a)^2/48 := by dsimp [m]; ring
  rwa [hmm,hd,show f b=logRateGap p q x by dsimp only [f]; rw [hb]] at hfb

#print axioms tiltedVariance_le_half_forces_gap

end KiwiLean.R552

