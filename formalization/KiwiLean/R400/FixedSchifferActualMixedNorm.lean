import KiwiLean.R400.FixedSchifferParametricSplice
import KiwiLean.R400.FixedSchifferBufferedMismatch
import KiwiLean.R400.FixedSchifferJointJet
import KiwiLean.R400.FixedSchifferScaledAnalyticJet
import Mathlib.Tactic.Positivity

/-!
# The actual compact Schiffer coefficient has quadratic mixed Fourier norm

On a neighborhood of the transition the coefficient factors exactly as
cutoff-bar / splice-partial times the actual analytic mismatch. Outside
the transition it is locally zero. This preserves C² across the support
boundary and makes the actual weighted Fourier input O(t²), not just
the pointwise Beltrami coefficient.
-/

namespace KiwiLean.R400.FixedSchifferActualMixedNorm

open Complex Set Filter Metric
open scoped Topology ContDiff
open FixedSchifferRawSplice FixedSchifferExterior FixedSchifferParametricSplice
open FixedSchifferCauchyMatching FixedSchifferBufferedMismatch
open FixedSchifferCompactSolve FixedSchifferMixedJetProduct FixedSchifferJointJet
open FixedSchifferScaledAnalyticJet FixedSchifferAxisFourier

noncomputable section

def spliceMuProfile {x : ℂ} (bump : ContDiffBump x) (C L t : ℝ) (f v E : ℂ→ℂ) :
    Plane→ℂ := fun p => supportedBeltrami (transition bump) (rawSplice bump C f v E t) (physical L p)

private theorem mixedAux_congr {F G : Plane→ℂ} {p : Plane} (h : F =ᶠ[nhds p] G) :
    mixedAuxProfile F p=mixedAuxProfile G p := by
  have hX : realPartialX F =ᶠ[nhds p] realPartialX G := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with q hq
    simp only [realPartialX,hq]
  simp only [mixedAuxProfile,h.eq_of_nhds,realPartialX,realPartialY,
    h.fderiv_eq (𝕜:=ℝ),hX.fderiv_eq (𝕜:=ℝ)]

private theorem mixedAux_zero (p : Plane) : mixedAuxProfile (fun _ => (0:ℂ)) p=0 := by
  have hX : realPartialX (fun _ => (0:ℂ)) = fun _ => (0:ℂ) := by
    funext q
    simp [realPartialX]
  simp [mixedAuxProfile,hX,realPartialY]

theorem transition_square {x : ℂ} {R L : ℝ} (bump : ContDiffBump x)
    (inside : transition bump ⊆ ball (0:ℂ) R) (Lp : 0<L) (fit : 2*R<L) :
    physical L ⁻¹' transition bump ⊆ Ioo (-(1/2):ℝ) (1/2) ×ˢ Ioo (-(1/2):ℝ) (1/2) := by
  intro p hp
  have rad : ‖physical L p‖<R := by simpa only [mem_ball,dist_zero_right] using inside hp
  have rx := (abs_re_le_norm (physical L p)).trans_lt rad
  have ry := (abs_im_le_norm (physical L p)).trans_lt rad
  rw [physical_re,abs_mul,abs_of_pos Lp] at rx
  rw [physical_im,abs_mul,abs_of_pos Lp] at ry
  have xsmall : |p.1|<1/2 := by
    apply (mul_lt_mul_iff_of_pos_left Lp).mp
    linarith
  have ysmall : |p.2|<1/2 := by
    apply (mul_lt_mul_iff_of_pos_left Lp).mp
    linarith
  exact ⟨abs_lt.mp xsmall,abs_lt.mp ysmall⟩

/-- The support is the actual cutoff collar; all regularity and the quadratic
bound hold for both signs of t. -/
theorem actual_supported_coefficient_Ctwo_quadratic
    {x : ℂ} {C L ε : ℝ} {f v E : ℂ→ℂ} {V : Set ℂ}
    (bump : ContDiffBump x) (cp : 0≤C) (Lp : 0<L) (ep : 0<ε)
    (vOpen : IsOpen V) (incl : transition bump ⊆ V)
    (af : AnalyticOnNhd ℂ f V) (av : AnalyticOnNhd ℂ v V) (ae : AnalyticOnNhd ℂ E V)
    (eValue : ∀ z∈V, E z=deriv f z*v z)
    (noCritical : ∀ z∈transition bump, deriv f z≠0)
    (legal : ∀ t : ℝ, |t|≤ε → ∀ z∈V, AnalyticAt ℂ f (adjustedMotion C v t z)) :
    ∃ δ M : ℝ, 0<δ ∧ 0≤M ∧ ∀ t : ℝ, |t|≤δ →
      ContDiff ℝ 2 (spliceMuProfile bump C L t f v E) ∧
      (∀ p : Plane, p∉physical L ⁻¹' transition bump → spliceMuProfile bump C L t f v E p=0) ∧
      ∀ p : Plane, ‖mixedAuxProfile (spliceMuProfile bump C L t f v E) p‖≤M*t^2 := by
  classical
  let K := transition bump
  let Kp := physical L ⁻¹' K
  have kc : IsCompact K := (isCompact_closedBall x bump.rOut).inter_right isOpen_ball.isClosed_compl
  have kpc : IsCompact Kp := compact_physical_preimage Lp.ne' kc
  let joint : ℝ × Plane→ℂ := fun q => quotientFactor bump C f v E (q.1,physical L q.2)
  have initial (p : Plane) (hp : p∈Kp) : ContDiffAt ℝ 2 joint (0,p) := by
    have base : physical L p∈V := incl hp
    have aux := quotientFactor_initial_smooth bump C (af _ base) (av _ base) (ae _ base) (noCritical _ hp)
    have P : ContDiffAt ℝ 2 (fun q : ℝ × Plane => (q.1,physical L q.2)) (0,p) :=
      contDiffAt_fst.prodMk ((physical L).contDiff.contDiffAt.comp (0,p) contDiffAt_snd)
    exact aux.fun_comp ((0:ℝ),p) P
  obtain ⟨d₁,N,d₁p,Np,jets⟩ := uniform_slice_mixed_jet_bound kpc initial
  obtain ⟨ρ,d₂,D,ρp,d₂p,Dp,cauchy⟩ :=
    quadratic_mismatch_all_orders_with_fixed_motion cp ep kc vOpen incl af av legal
  let δ := min ε (min d₁ d₂)
  let A := max D (max (L*(D/ρ)) (L^2*((2*D)/ρ^2)))
  let U := 1+4*‖twoPi⁻¹‖+4*‖twoPi⁻¹‖^2
  have Ap : 0≤A := Dp.trans (le_max_left _ _)
  have Up : 0≤U := by dsimp [U]; positivity
  refine ⟨δ,U*(N*A),lt_min ep (lt_min d₁p d₂p),mul_nonneg Up (mul_nonneg Np Ap),?_⟩
  intro t ht
  let F := spliceMuProfile bump C L t f v E
  let J : Plane→ℂ := fun p => joint (t,p)
  let M : Plane→ℂ := fun p => mismatch C f v t (physical L p)
  have hε : |t|≤ε := ht.trans (min_le_left _ _)
  have h₁ : |t|≤d₁ := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : |t|≤d₂ := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have zero (p : Plane) (hp : p∉Kp) : F p=0 := by
    change physical L p∉transition bump at hp
    simp [F,spliceMuProfile,supportedBeltrami,hp]
  have outside (p : Plane) (hp : p∉Kp) : F =ᶠ[nhds p] (fun _ => (0:ℂ)) := by
    filter_upwards [kpc.isClosed.isOpen_compl.mem_nhds hp] with u hu
    exact zero u hu
  have inside (p : Plane) (hp : p∈Kp) : F =ᶠ[nhds p] (fun u => J u*M u) := by
    filter_upwards [(physical L).continuous.continuousAt.eventually (vOpen.mem_nhds (incl hp))] with u hu
    exact supportedBeltrami_as_product bump cp (af _ hu) (av _ hu) (ae _ hu)
      (legal t hε _ hu) (eValue _ hu)
  have analyticMismatch (p : Plane) (hp : p∈Kp) :
      AnalyticAt ℂ (mismatch C f v t) (physical L p) := (cauchy t h₂ _ hp).1
  have smoothMismatch (p : Plane) (hp : p∈Kp) : ContDiffAt ℝ 2 M p :=
    (((analyticMismatch p hp).contDiffAt (n:=2)).restrict_scalars ℝ).fun_comp p
      (physical L).contDiff.contDiffAt
  have mbound (p : Plane) (hp : p∈Kp) : MixedJetBound M p (A*t^2) := by
    have B := (cauchy t h₂ _ hp).2
    have b₀ : ‖mismatch C f v t (physical L p)‖≤D*t^2 := by
      simpa only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one] using B 0
    have b₁ : ‖deriv (mismatch C f v t) (physical L p)‖≤(D/ρ)*t^2 := by
      simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one,mul_div_right_comm] using B 1
    have b₂ : ‖deriv (deriv (mismatch C f v t)) (physical L p)‖≤((2*D)/ρ^2)*t^2 := by
      have b := B 2
      rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at b
      norm_num at b
      convert b using 1
      ring
    have m := physical_mixed_jet_bound Lp.le (analyticMismatch p hp) b₀ b₁ b₂
    have maxEq : max (D*t^2) (max (L*(D/ρ*t^2)) (L^2*((2*D)/ρ^2*t^2)))=A*t^2 := by
      rw [← mul_assoc L,← mul_assoc (L^2),← max_mul_of_nonneg _ _ (sq_nonneg t),← max_mul_of_nonneg _ _ (sq_nonneg t)]
    rw [maxEq] at m
    exact m
  refine ⟨contDiff_iff_contDiffAt.2 ?_,zero,?_⟩
  · intro p
    by_cases hp : p∈Kp
    · exact ((jets t h₁ p hp).1.mul (smoothMismatch p hp)).congr_of_eventuallyEq (inside p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (outside p hp)
  · intro p
    by_cases hp : p∈Kp
    · rw [mixedAux_congr (inside p hp)]
      have bd := mixed_aux_product_bound (jets t h₁ p hp).1 (smoothMismatch p hp) Np
        (jets t h₁ p hp).2 (mbound p hp)
      change ‖mixedAuxProfile (fun u => J u*M u) p‖≤U*(N*A)*t^2
      exact bd.trans_eq (by change U*(N*(A*t^2))=U*(N*A)*t^2; ring)
    · rw [mixedAux_congr (outside p hp),mixedAux_zero,norm_zero]
      exact mul_nonneg (mul_nonneg Up (mul_nonneg Np Ap)) (sq_nonneg t)

end
end KiwiLean.R400.FixedSchifferActualMixedNorm
