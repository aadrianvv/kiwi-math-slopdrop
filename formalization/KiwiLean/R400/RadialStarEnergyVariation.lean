import KiwiLean.R400.RadialStarFlux
import KiwiLean.R400.RadialStarClip

/-! # Actual box energy under the clipped flux variation

This lemma proves the quadratic competitor inequality by differentiating
the actual smooth clip applied to the two actual real potentials. On our
finite slit-box tiling, the boundary conditions are preserved and the
right-hand integrals add. The separate Green and seam identities determine
the pairing; it is not assumed to be the required number here.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Topology

namespace KiwiLean.R400.RadialStarEnergyVariation

open RadialStarClip

noncomputable section

abbrev R2 := ℝ × ℝ

def dx (v : R2 → ℝ) (p : R2) : ℝ := fderiv ℝ v p (1,0)
def dy (v : R2 → ℝ) (p : R2) : ℝ := fderiv ℝ v p (0,1)

def gradientEnergy (v : R2 → ℝ) (p : R2) : ℝ := dx v p ^ 2 + dy v p ^ 2
def gradientPair (v u : R2 → ℝ) (p : R2) : ℝ := dx v p * dx u p + dy v p * dy u p

def energy (S : Set R2) (v : R2 → ℝ) : ℝ := ∫ p in S, gradientEnergy v p
def pairing (S : Set R2) (v u : R2 → ℝ) : ℝ := ∫ p in S, gradientPair v u p

def unclip (v u : R2 → ℝ) (e : ℝ) (p : R2) : ℝ :=
  (1+e) * v p - e * u p

def vary (v u : R2 → ℝ) (e : ℝ) (p : R2) : ℝ :=
  clip e (unclip v u e p)

theorem energy_nonneg (S : Set R2) (v : R2 → ℝ) : 0 ≤ energy S v :=
  integral_nonneg (fun p => add_nonneg (sq_nonneg (dx v p)) (sq_nonneg (dy v p)))

theorem unclip_smooth {O : Set R2} {v u : R2 → ℝ} (e : ℝ)
    (hV : ContDiffOn ℝ 1 v O) (hU : ContDiffOn ℝ 1 u O) :
    ContDiffOn ℝ 1 (unclip v u e) O :=
  (contDiffOn_const.mul hV).sub (contDiffOn_const.mul hU)

theorem vary_smooth {O : Set R2} {v u : R2 → ℝ} {e : ℝ} (he : 0 < e)
    (hV : ContDiffOn ℝ 1 v O) (hU : ContDiffOn ℝ 1 u O) :
    ContDiffOn ℝ 1 (vary v u e) O :=
  (clip_contDiff he).comp_contDiffOn (unclip_smooth e hV hU)

theorem vary_zero {v u : R2 → ℝ} {e : ℝ} (he : 0 < e) {p : R2}
    (hv : v p = 0) (hu : 0 ≤ u p) : vary v u e p = 0 := by
  apply clip_zero he
  unfold unclip
  rw [hv, mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg he.le hu)

theorem vary_one {v u : R2 → ℝ} {e : ℝ} (he : 0 < e) {p : R2}
    (hv : v p = 1) (hu : u p ≤ 1) : vary v u e p = 1 := by
  apply clip_one he
  unfold unclip
  rw [hv, mul_one]
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr hu)]

private theorem unclip_hasFDerivAt {v u : R2 → ℝ} {p : R2} (e : ℝ)
    (hV : DifferentiableAt ℝ v p) (hU : DifferentiableAt ℝ u p) :
    HasFDerivAt (unclip v u e) ((1+e) • fderiv ℝ v p - e • fderiv ℝ u p) p :=
  (hV.hasFDerivAt.const_mul (1+e)).fun_sub (hU.hasFDerivAt.const_mul e)

private theorem vary_hasFDerivAt {v u : R2 → ℝ} {p : R2} {e : ℝ} (he : 0 < e)
    (hV : DifferentiableAt ℝ v p) (hU : DifferentiableAt ℝ u p) :
    HasFDerivAt (vary v u e)
      (clipPrime e (unclip v u e p) • ((1+e) • fderiv ℝ v p - e • fderiv ℝ u p)) p := by
  have h := (clip_hasDerivAt he (unclip v u e p)).hasFDerivAt.comp p (unclip_hasFDerivAt e hV hU)
  have eq : clipPrime e (unclip v u e p) • ((1+e) • fderiv ℝ v p - e • fderiv ℝ u p) =
      (ContinuousLinearMap.toSpanSingleton ℝ (clipPrime e (unclip v u e p))).comp
        ((1+e) • fderiv ℝ v p - e • fderiv ℝ u p) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [eq]
  exact h

theorem unclip_gradientEnergy {v u : R2 → ℝ} {p : R2} (e : ℝ)
    (hV : DifferentiableAt ℝ v p) (hU : DifferentiableAt ℝ u p) :
    gradientEnergy (unclip v u e) p =
      (1+e)^2*gradientEnergy v p - 2*e*(1+e)*gradientPair v u p + e^2*gradientEnergy u p := by
  simp only [gradientEnergy, gradientPair, dx, dy, (unclip_hasFDerivAt e hV hU).fderiv,
    sub_apply, smul_apply, smul_eq_mul]
  ring

theorem vary_gradientEnergy_le {v u : R2 → ℝ} {p : R2} {e : ℝ} (he : 0 < e)
    (hV : DifferentiableAt ℝ v p) (hU : DifferentiableAt ℝ u p) :
    gradientEnergy (vary v u e) p ≤ (1+e^2)^2 * gradientEnergy (unclip v u e) p := by
  obtain ⟨nonneg,le⟩ := clipPrime_bounds he (unclip v u e p)
  have d : fderiv ℝ (vary v u e) p =
      clipPrime e (unclip v u e p) • fderiv ℝ (unclip v u e) p := by
    rw [(vary_hasFDerivAt he hV hU).fderiv, (unclip_hasFDerivAt e hV hU).fderiv]
  have sq := pow_le_pow_left₀ nonneg le 2
  calc
    _ = (clipPrime e (unclip v u e p))^2 * gradientEnergy (unclip v u e) p := by
      simp only [gradientEnergy, dx, dy, d, smul_apply, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sq (by unfold gradientEnergy; positivity)

private theorem dx_contOn {O : Set R2} {v : R2 → ℝ} (op : IsOpen O)
    (hV : ContDiffOn ℝ 1 v O) : ContinuousOn (dx v) O :=
  (hV.continuousOn_fderiv_of_isOpen op (by norm_num)).clm_apply continuousOn_const

private theorem dy_contOn {O : Set R2} {v : R2 → ℝ} (op : IsOpen O)
    (hV : ContDiffOn ℝ 1 v O) : ContinuousOn (dy v) O :=
  (hV.continuousOn_fderiv_of_isOpen op (by norm_num)).clm_apply continuousOn_const

private theorem energy_integrableOn {S O : Set R2} {v : R2 → ℝ}
    (c : IsCompact S) (op : IsOpen O) (inside : S ⊆ O) (hV : ContDiffOn ℝ 1 v O) :
    IntegrableOn (gradientEnergy v) S :=
  (((dx_contOn op hV).pow 2).add ((dy_contOn op hV).pow 2)).mono inside
    |>.integrableOn_compact c

private theorem pair_integrableOn {S O : Set R2} {v u : R2 → ℝ}
    (c : IsCompact S) (op : IsOpen O) (inside : S ⊆ O)
    (hV : ContDiffOn ℝ 1 v O) (hU : ContDiffOn ℝ 1 u O) :
    IntegrableOn (gradientPair v u) S :=
  (((dx_contOn op hV).mul (dx_contOn op hU)).add ((dy_contOn op hV).mul (dy_contOn op hU))).mono inside
    |>.integrableOn_compact c

/-- Integrated exact soft competitor inequality on an actual compact box (or
any compact subset of the common open differentiability region). -/
theorem vary_energy_le {S O : Set R2} {v u : R2 → ℝ} {e : ℝ}
    (he : 0 < e) (c : IsCompact S) (op : IsOpen O) (inside : S ⊆ O)
    (hV : ContDiffOn ℝ 1 v O) (hU : ContDiffOn ℝ 1 u O) :
    energy S (vary v u e) ≤ (1+e^2)^2 *
      ((1+e)^2 * energy S v - 2*e*(1+e)*pairing S v u + e^2*energy S u) := by
  have dV (p : R2) (hp : p ∈ S) : DifferentiableAt ℝ v p :=
    (hV.contDiffAt (op.mem_nhds (inside hp))).differentiableAt (by norm_num)
  have dU (p : R2) (hp : p ∈ S) : DifferentiableAt ℝ u p :=
    (hU.contDiffAt (op.mem_nhds (inside hp))).differentiableAt (by norm_num)
  have iv := energy_integrableOn c op inside hV
  have iu := energy_integrableOn c op inside hU
  have ip := pair_integrableOn c op inside hV hU
  have actual := energy_integrableOn c op inside (vary_smooth he hV hU)
  have upper := (energy_integrableOn c op inside (unclip_smooth e hV hU)).const_mul ((1+e^2)^2)
  calc
    _ ≤ ∫ p in S, (1+e^2)^2 * gradientEnergy (unclip v u e) p :=
      setIntegral_mono_on actual upper c.measurableSet
        (fun p hp => vary_gradientEnergy_le he (dV p hp) (dU p hp))
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      calc
        _ = ∫ p in S, (1+e)^2*gradientEnergy v p - 2*e*(1+e)*gradientPair v u p +
              e^2*gradientEnergy u p :=
          setIntegral_congr_fun c.measurableSet
            (fun p hp => unclip_gradientEnergy e (dV p hp) (dU p hp))
        _ = _ := by
          have si := integral_sub (iv.const_mul ((1+e)^2)) (ip.const_mul (2*e*(1+e)))
          have ad := integral_add ((iv.const_mul ((1+e)^2)).sub (ip.const_mul (2*e*(1+e))))
            (iu.const_mul (e^2))
          simp only [Pi.sub_apply] at ad si
          rw [ad, si, integral_const_mul, integral_const_mul, integral_const_mul]
          rfl

/-- An actual normalized lift pairs with any test by scaling the checked
Cauchy--Riemann rectangle pairing. -/
theorem pairing_normalized_eq {φ : ℂ → ℂ} {S : Set R2} (W : ℝ) (v : R2 → ℝ)
    (hs : MeasurableSet S) (an : ∀ p ∈ S, AnalyticAt ℂ φ (RadialStarFlux.j p)) :
    pairing S v (RadialStarFlux.normalized φ W) = W⁻¹ * ∫ p in S, RadialStarFlux.paired φ v p := by
  unfold pairing
  rw [← integral_const_mul]
  apply setIntegral_congr_fun hs
  intro p hp
  have eq := (RadialStarFlux.normalized_hasFDerivAt W (an p hp)).fderiv
  simp only [gradientPair, dx, dy, RadialStarFlux.paired, eq, smul_apply, smul_eq_mul,
    RadialStarFlux.realLiftDeriv_x, RadialStarFlux.realLiftDeriv_y]
  ring

/-- Sum the actual integrated variation over a finite collection of boxes.
The fixed flux is obtained separately by summing the local Green identities;
the lemma itself computes the admissible perturbed-energy comparison. -/
theorem finite_box_energy_ge_flux {ι : Type*} (s : Finset ι) (S O : ι → Set R2)
    (compact : ∀ i ∈ s, IsCompact (S i)) (op : ∀ i ∈ s, IsOpen (O i))
    (inside : ∀ i ∈ s, S i ⊆ O i) (u : R2 → ℝ)
    (smoothU : ∀ i ∈ s, ContDiffOn ℝ 1 u (O i))
    (good : (ι → R2 → ℝ) → Prop)
    (smooth : ∀ v, good v → ∀ i ∈ s, ContDiffOn ℝ 1 (v i) (O i))
    (closed : ∀ v, good v → ∀ e, 0 < e → good (fun i => vary (v i) u e))
    (F : ℝ) (flux : ∀ v, good v → ∑ i ∈ s, pairing (S i) (v i) u = F)
    (v₀ : ι → R2 → ℝ) (init : good v₀) : F ≤ ∑ i ∈ s, energy (S i) (v₀ i) := by
  let A := {v : ι → R2 → ℝ // good v}
  let E : A → ℝ := fun v => ∑ i ∈ s, energy (S i) (v.1 i)
  let C := ∑ i ∈ s, energy (S i) u
  have en (v : A) : 0 ≤ E v := Finset.sum_nonneg fun i _ => energy_nonneg (S i) (v.1 i)
  have vari (v : A) (e : ℝ) (he : 0 < e) : ∃ a : A,
      E a ≤ (1+e^2)^2*((1+e)^2*E v - 2*e*(1+e)*F+e^2*C) := by
    refine ⟨⟨fun i => vary (v.1 i) u e, closed _ v.2 e he⟩, ?_⟩
    calc
      _ ≤ ∑ i ∈ s, (1+e^2)^2*((1+e)^2*energy (S i) (v.1 i) -
          2*e*(1+e)*pairing (S i) (v.1 i) u+e^2*energy (S i) u) := by
        apply Finset.sum_le_sum
        intro i hi
        exact vary_energy_le he (compact i hi) (op i hi) (inside i hi)
          (smooth _ v.2 i hi) (smoothU i hi)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, flux _ v.2]
  exact energy_least_lower_of_clipped_competitors E en F C vari ⟨v₀, init⟩

end

end KiwiLean.R400.RadialStarEnergyVariation
