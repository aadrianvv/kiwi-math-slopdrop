import KiwiLean.R405.NormalizeGerm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # R405: normalization of the whole pointed analytic parametrization

We reduce an arbitrary nonconstant first germ to an actual positive power in a
biholomorphic local coordinate. The normalized primitive disk is then obtained
from the actual second germ, including branched first coordinates and singular
image points. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- An analytic unit at zero admits an analytic b-th root there. Normalization
by its value pins the principal branch at 1 even if the original value lies on
the negative real axis. -/
theorem analytic_unit_root {b : ℕ} (hb : 0<b) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 ≠ 0 ∧ ∀ z, B z ^ b = g z := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) hb
  have hc0 : c ≠ 0 := fun h => hg0 (by rw [← hc,h,zero_pow hb.ne'])
  let B (z : ℂ) := c * (g z / g 0)^((b:ℂ)⁻¹)
  have hq : AnalyticAt ℂ (fun z => g z / g 0) 0 :=
    hg.fun_div analyticAt_const hg0
  have hs : (g 0 / g 0) ∈ Complex.slitPlane := by simp [hg0]
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.fun_mul (hq.cpow analyticAt_const hs)
  refine ⟨B,hB,by simpa [B,hg0] using hc0, fun z => ?_⟩
  rw [show B z = c*(g z/g 0)^((b:ℂ)⁻¹) from rfl, mul_pow, hc,
    Complex.cpow_nat_inv_pow _ hb.ne']
  field_simp

/-- A nonzero nonunit holomorphic germ becomes a pure positive power by a
biholomorphic local parameter, with an explicit analytic inverse germ. -/
theorem centered_monomial_coordinate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 = 0) (hne : ¬(∀ᶠ z in 𝓝 0, f z=0)) :
    ∃ (k : ℕ) (u v : ℂ → ℂ), 0<k ∧ AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧
      u 0=0 ∧ v 0=0 ∧ deriv u 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, v (u z)=z) ∧ (∀ᶠ s in 𝓝 0, u (v s)=s) ∧
      (∀ᶠ z in 𝓝 0, f z=(u z)^k) := by
  obtain ⟨k,g,hg,hg0,hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have he : f 0=((0:ℂ)-0)^k • g 0 := hfg.self_of_nhds
  have hk : 0<k := by
    by_contra! h
    obtain rfl : k=0 := by omega
    exact hg0 (by simpa [hf0] using he.symm)
  obtain ⟨B,hB,hB0,hroot⟩ := analytic_unit_root hk hg hg0
  let u (z : ℂ) := z*B z
  have hu : AnalyticAt ℂ u 0 := analyticAt_id.fun_mul hB
  have hu0 : u 0=0 := zero_mul _
  have hud : deriv u 0 ≠ 0 := by
    have H := ((hasDerivAt_id (0:ℂ)).mul hB.differentiableAt.hasDerivAt).deriv
    have H' : deriv u 0=B 0 := by
      change deriv (id * B) 0 = B 0
      simpa using H
    exact H'.trans_ne hB0
  let v := hu.hasStrictDerivAt.localInverse u (deriv u 0) 0 hud
  have hv : AnalyticAt ℂ v (u 0) := hu.analyticAt_localInverse hud
  have Hleft : ∀ᶠ z in 𝓝 0, v (u z)=z := hu.hasStrictDerivAt.eventually_left_inverse hud
  have Hright : ∀ᶠ z in 𝓝 (u 0), u (v z)=z := hu.hasStrictDerivAt.eventually_right_inverse hud
  have hv0 : v 0=0 := by simpa only [hu0] using Hleft.self_of_nhds
  refine ⟨k,u,v,hk,hu,hu0 ▸ hv,hu0,hv0,hud,Hleft,hu0 ▸ Hright,?_⟩
  filter_upwards [hfg] with z hz
  simpa [u,mul_pow,hroot] using hz

/-- Local normalized disk for an actual holomorphic map of a parameter disk to
the bidisk, not only when the given first component already is a monomial. -/
theorem normalize_analytic_pair {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0=0) (hne : ¬(∀ᶠ z in 𝓝 0, f z=0)) (hg : AnalyticAt ℂ g 0) :
    ∃ (b l : ℕ) (u v G : ℂ → ℂ), 0<b ∧ 0<l ∧
      AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0=0 ∧ v 0=0 ∧ deriv u 0≠0 ∧
      (∀ᶠ z in 𝓝 0, v (u z)=z) ∧ (∀ᶠ s in 𝓝 0, u (v s)=s) ∧ AnalyticAt ℂ G 0 ∧
      (∀ᶠ z in 𝓝 0, (f z,g z)=(((u z)^b)^l,G ((u z)^b))) ∧
      ∃ r : ℝ, 0<r ∧ InjOn (fun s : ℂ => (s^l,G s)) (Metric.ball 0 r) := by
  obtain ⟨k,u,v,hk,hu,hv,hu0,hv0,hud,hL,hR,hm⟩ := centered_monomial_coordinate hf hf0 hne
  have hg' : AnalyticAt ℂ g (v 0) := hv0.symm ▸ hg
  have hvG : AnalyticAt ℂ (fun z => g (v z)) 0 := hg'.comp (f := v) hv
  obtain ⟨p,hp⟩ := hvG
  obtain ⟨b,l,hb,hl,hkbl,G,hG,H,hinj⟩ := normalize_monomial_germ hk hp
  have huT : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
  refine ⟨b,l,u,v,G,hb,hl,hu,hv,hu0,hv0,hud,hL,hR,hG.analyticAt,?_,hinj⟩
  filter_upwards [hm,hL,H.comp_tendsto huT] with z h1 h2 h3
  change (((u z)^b)^l,G ((u z)^b)) = ((u z)^k,g (v (u z))) at h3
  rw [h2] at h3
  rw [h1]
  exact h3.symm

#print axioms normalize_analytic_pair
end KiwiLean.R405
