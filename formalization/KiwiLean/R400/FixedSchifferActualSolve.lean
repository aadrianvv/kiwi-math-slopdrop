import KiwiLean.R400.FixedSchifferActualMixedNorm

/-!
# The compact Fourier solve for the actual Schiffer coefficient

The norm input is the genuine compact C² raw-splice coefficient,
not an abstract small coefficient. This gives a real time family of
actual solutions with globally controlled Lipschitz correction O(t²).
The coefficient equality is required only at small time in the disk.
-/

namespace KiwiLean.R400.FixedSchifferActualSolve

open Complex Set Filter Metric
open scoped Topology NNReal
open FixedSchifferRawSplice FixedSchifferExterior FixedSchifferStraighteningControl
open FixedSchifferActualMixedNorm FixedSchifferScaledAnalyticJet FixedSchifferCompactSolve
open FixedSchifferSmallSourceChange FixedSchifferFourierWeight

noncomputable section

theorem exists_quadratic_actual_splice_solutions
    {x : ℂ} {C R ε : ℝ} {f v E : ℂ→ℂ} {V : Set ℂ}
    (bump : ContDiffBump x) (cp : 0≤C) (Rp : 0<R) (ep : 0<ε)
    (vOpen : IsOpen V) (incl : transition bump ⊆ V)
    (inside : transition bump ⊆ ball (0:ℂ) R)
    (af : AnalyticOnNhd ℂ f V) (av : AnalyticOnNhd ℂ v V) (ae : AnalyticOnNhd ℂ E V)
    (eValue : ∀ z∈V, E z=deriv f z*v z)
    (noCritical : ∀ z∈transition bump, deriv f z≠0)
    (legal : ∀ t : ℝ, |t|≤ε → ∀ z∈V, AnalyticAt ℂ f (adjustedMotion C v t z)) :
    ∃ (A δ : ℝ) (h : ℝ→ℂ→ℂ) (k : ℝ→ℝ≥0), 0≤A ∧ 0<δ ∧
      ∀ t : ℝ, k t<1 ∧ (k t:ℝ)≤1/2 ∧ (k t:ℝ)≤A*t^2 ∧
        h t 0=0 ∧ LipschitzWith (k t) (h t) ∧ Differentiable ℝ (h t) ∧
        (|t|<δ → ∀ z∈ball (0:ℂ) R,
          wirtingerBar (fderiv ℝ (bend (h t)) z)=
            supportedBeltrami (transition bump) (rawSplice bump C f v E t) z*
              wirtinger (fderiv ℝ (bend (h t)) z)) := by
  let L := 2*R+1
  have Lp : 0<L := by dsimp [L]; linarith
  have fit : 2*R<L := by dsimp [L]; linarith
  let K := physical L ⁻¹' transition bump
  have closed : IsClosed K :=
    (isClosed_closedBall.inter isOpen_ball.isClosed_compl).preimage (physical L).continuous
  have square := transition_square bump inside Lp fit
  obtain ⟨d₀,M,d₀p,Mnon,regular⟩ :=
    actual_supported_coefficient_Ctwo_quadratic bump cp Lp ep vOpen incl af av ae eValue noCritical legal
  let S := ‖inverseWeights‖*M
  have Snon : 0≤S := mul_nonneg (norm_nonneg _) Mnon
  have c : ContinuousAt (fun t : ℝ => S*t^2) 0 := by fun_prop
  have start : S*(0:ℝ)^2<1/6 := by norm_num
  have near : ∀ᶠ t : ℝ in nhds (0:ℝ), S*t^2<1/6 :=
    c.eventually (isOpen_Iio.mem_nhds start)
  obtain ⟨d₁,d₁p,d₁sub⟩ := Metric.mem_nhds_iff.1 near
  let δ := min d₀ d₁
  have pointwise (t : ℝ) : ∃ (h : ℂ→ℂ) (k : ℝ≥0), k<1 ∧ (k:ℝ)≤1/2 ∧
      (k:ℝ)≤(3*S)*t^2 ∧ h 0=0 ∧ LipschitzWith k h ∧ Differentiable ℝ h ∧
      (|t|<δ → ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ (bend h) z)=
        supportedBeltrami (transition bump) (rawSplice bump C f v E t) z*
          wirtinger (fderiv ℝ (bend h) z)) := by
    by_cases ht : |t|<δ
    · have t₀ := ht.trans_le (min_le_left d₀ d₁)
      have t₁ := ht.trans_le (min_le_right d₀ d₁)
      have halfSmall : S*t^2<1/6 := d₁sub (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using t₁)
      have small : ‖inverseWeights‖*(M*t^2)<1/3 := by rw [← mul_assoc]; linarith
      obtain ⟨smooth,supported,aux⟩ := regular t t₀.le
      obtain ⟨h,k,hk,kBound,base,lip,diff,solves⟩ := exists_small_beltrami_solution_of_compact_Ctwo
        Lp fit smooth closed supported square (mul_nonneg Mnon (sq_nonneg t)) (fun x _ y _ => aux (x,y)) small
      have boundForm : 3*‖inverseWeights‖*(M*t^2)=(3*S)*t^2 := by dsimp [S]; ring
      rw [boundForm] at kBound
      refine ⟨h,k,hk,by linarith, kBound,base,lip,diff,?_⟩
      intro _ z hz
      have sol := solves z hz
      simpa only [spliceMuProfile,physical_inverse Lp.ne'] using sol
    · refine ⟨fun _ => 0,0,zero_lt_one,by norm_num,?_,rfl,?_,differentiable_const _,?_⟩
      · exact mul_nonneg (mul_nonneg (by norm_num) Snon) (sq_nonneg t)
      · exact LipschitzWith.const _
      · exact fun h => (ht h).elim
  choose h k hspec using pointwise
  exact ⟨3*S,δ,h,k,mul_nonneg (by norm_num) Snon,lt_min d₀p d₁p,hspec⟩

end
end KiwiLean.R400.FixedSchifferActualSolve
