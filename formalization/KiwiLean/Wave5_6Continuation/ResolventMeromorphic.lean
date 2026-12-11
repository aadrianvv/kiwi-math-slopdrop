import KiwiLean.Wave5_6Continuation.ResolventChart

namespace KiwiLean.Wave5_6.Continuation
open Matrix Filter
open scoped Topology Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def scalarRankChart {n : ℕ} (T : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E)
    (L : E →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  let R := rankResidual T m U P
  let y := chartNumerator R m U P x z
  L (powerGeom T m z y) / chartDet R m U P z

omit [CompleteSpace E] in
theorem powerGeom_apply_analytic {T : End E} {m : ℕ} {y : ℂ → E} {z : ℂ}
    (hy : AnalyticAt ℂ y z) : AnalyticAt ℂ (fun w => powerGeom T m w (y w)) z := by
  simp only [powerGeom,_root_.sum_apply,smul_pow,_root_.smul_apply]
  apply Finset.analyticAt_fun_sum
  intro j _
  have H : AnalyticAt ℂ (fun w : ℂ => w^j) z := by fun_prop
  exact H.fun_smul (((T^j).analyticAt _).fun_comp hy)

theorem scalarRankChart_meromorphic {n : ℕ} (T : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E)
    (L : E →L[ℂ] ℂ) {z : ℂ} (h : ‖z^m • rankResidual T m U P‖ < 1) :
    MeromorphicAt (scalarRankChart T m U P x L) z := by
  have H := powerGeom_apply_analytic (T:=T) (m:=m) (chartNum_analytic h U P x)
  exact ((L.analyticAt _).fun_comp H).meromorphicAt.div (chartDet_analytic h U P).meromorphicAt

theorem scalarRankChart_eq {n : ℕ} (T : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E)
    (L : E →L[ℂ] ℂ) {z : ℂ} (h : ‖z^m • rankResidual T m U P‖ < 1)
    (hz : ‖z • T‖ < 1) (hD : chartDet (rankResidual T m U P) m U P z ≠ 0) :
    scalarRankChart T m U P x L z = L (zResolvent T z x) := by
  let R := rankResidual T m U P
  let c := chartDet R m U P z
  let y := chartNumerator R m U P x z
  have hf : (1 - z^m • T^m) y = c • x := chart_solve T m U P x h
  have he : (1 - z • T) (powerGeom T m z y) = c • x := by
    change ((1 - z • T) * powerGeom T m z) y = _
    rw [powerGeom_mul_rev,hf]
  have hI := Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hz)
  have he' : powerGeom T m z y = c • zResolvent T z x := by
    have H := congrArg (zResolvent T z) he
    rw [ContinuousLinearMap.map_smul] at H
    change ((Ring.inverse (1 - z • T)) * (1 - z • T)) (powerGeom T m z y) = _ at H
    rwa [hI,one_apply_eq_self] at H
  change L (powerGeom T m z y) / c = _
  rw [he',L.map_smul,smul_eq_mul,mul_comm c,mul_div_cancel_right₀ _ hD]

theorem scalarRankChart_germ {n : ℕ} (T : End E) {m : ℕ} (hm : 0 < m)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E) (L : E →L[ℂ] ℂ) :
    scalarRankChart T m U P x L =ᶠ[𝓝 0] fun z => L (zResolvent T z x) := by
  let R := rankResidual T m U P
  have h0 : ‖(0:ℂ)^m • R‖ < 1 := by simp [zero_pow hm.ne']
  have ht0 : ‖(0:ℂ) • T‖ < 1 := by simp
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z^m • R‖ < 1 := by
    have hc : ContinuousAt (fun z : ℂ => ‖z^m • R‖) 0 := by fun_prop
    exact hc.eventually_lt continuousAt_const h0
  have ht1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z • T‖ < 1 := by
    have hc : ContinuousAt (fun z : ℂ => ‖z • T‖) 0 := by fun_prop
    exact hc.eventually_lt continuousAt_const ht0
  have hD : ∀ᶠ z : ℂ in 𝓝 0, chartDet R m U P z ≠ 0 := by
    have hc := (chartDet_analytic h0 U P).continuousAt
    have H := chartDet_at_zero R hm U P
    exact hc.eventually_ne (by rw [H]; norm_num)
  filter_upwards [h1,ht1,hD] with z h1 ht1 hD
  exact scalarRankChart_eq T m U P x L h1 ht1 hD

/-- Finite-rank approximation of a positive power gives a meromorphic
chart on any prescribed disk, with the germ of the actual resolvent. -/
theorem meromorphic_chart_on_ball (T : End E) {m : ℕ} (hm : 0 < m)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : (Fin n → ℂ) →L[ℂ] E)
      (P : E →L[ℂ] (Fin n → ℂ)), ‖rankResidual T m U P‖ < ε)
    (x : E) (L : E →L[ℂ] ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ F : ℂ → ℂ, MeromorphicOn F (Metric.ball 0 r) ∧
      F =ᶠ[𝓝 0] fun z => L (zResolvent T z x) := by
  have hrp : 0 < r^m := pow_pos hr _
  obtain ⟨n,U,P,hA⟩ := hApprox ((r^m)⁻¹) (inv_pos.mpr hrp)
  refine ⟨scalarRankChart T m U P x L, ?_,scalarRankChart_germ T hm U P x L⟩
  intro z hz
  have hZ : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hz)
  have hrZ : ‖z‖^m ≤ r^m := pow_le_pow_left₀ (norm_nonneg _) hZ _
  apply scalarRankChart_meromorphic
  rw [norm_smul,norm_pow]
  calc ‖z‖^m * ‖rankResidual T m U P‖ ≤ r^m * ‖rankResidual T m U P‖ :=
           mul_le_mul_of_nonneg_right hrZ (norm_nonneg _)
       _ < r^m * (r^m)⁻¹ := mul_lt_mul_of_pos_left hA hrp
       _ = 1 := mul_inv_cancel₀ (ne_of_gt hrp)

#print axioms meromorphic_chart_on_ball
end KiwiLean.Wave5_6.Continuation
