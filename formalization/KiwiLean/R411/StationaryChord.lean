import KiwiLean.R411.ConvexPhase

/-! # Stationary phase bound on compact positive intervals -/
noncomputable section
namespace KiwiLean.R411.Oscillation
open Set Real MeasureTheory intervalIntegral

namespace Phase
variable {φ v : ℝ → ℝ} {p T a b u : ℝ} (P : Phase φ v p T a b)
include P

private theorem single (hu : u ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) (nz : speed v T x ≠ 0) :
    jac (speed v T) x * √(rise φ T u x) ≤ (√p)⁻¹ :=
  (P.local_bound hu hx nz).trans (inv_anti₀ (sqrt_pos.mpr P.hp)
    (le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) (P.xp hx).le)))

theorem two_sides (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y)
    (s : ℝ) :
    (density (rise φ T u) (speed v T) a u (rise φ T u a) s +
     density (rise φ T u) (speed v T) u b (rise φ T u b) s) * √s ≤ (√p)⁻¹ := by
  have L := P.left hu minim
  have R := P.right hu minim
  have XL {x : ℝ} (hx : x ∈ Ioo a u) : x ∈ Icc a b := ⟨hx.1.le,hx.2.le.trans hu.2⟩
  have XR {x : ℝ} (hx : x ∈ Ioo u b) : x ∈ Icc a b := ⟨hu.1.trans hx.1.le,hx.2.le⟩
  by_cases l : s ∈ Ioo 0 (rise φ T u a)
  · rw [← L.image] at l
    obtain ⟨x,hx,rfl⟩ := l
    rw [L.density_apply hx]
    by_cases r : rise φ T u x ∈ Ioo 0 (rise φ T u b)
    · rw [← R.image] at r
      obtain ⟨y,hy,eq⟩ := r
      have right := P.local_bound hu (XR hy) (R.nz y hy)
      rw [eq] at right
      rw [← eq,R.density_apply hy,eq,add_mul]
      exact (add_le_add (P.local_bound hu (XL hx) (L.nz x hx)) right).trans
        (jac_pair (P.xp (XL hx)) (P.xp (XR hy)) P.ht P.hp
          (P.equal_height (XL hx) (XR hy) (hx.2.trans hy.1) eq.symm))
    · rw [density,indicator_of_notMem r,add_zero]
      exact P.single hu (XL hx) (L.nz x hx)
  · rw [density,indicator_of_notMem l,zero_add]
    by_cases r : s ∈ Ioo 0 (rise φ T u b)
    · rw [← R.image] at r
      obtain ⟨y,hy,rfl⟩ := r
      rw [R.density_apply hy]
      exact P.single hu (XR hy) (R.nz y hy)
    · rw [density,indicator_of_notMem r,zero_mul]
      positivity

theorem shifted_bound (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y) :
    ‖∫ x in Ioc a b, (√x)⁻¹ • wave (rise φ T u x)‖ ≤ 2.78 / √p := by
  let θ := rise φ T u
  let B := max (θ a) (θ b)
  let l := density θ (speed v T) a u (θ a)
  let r := density θ (speed v T) u b (θ b)
  let f (x : ℝ) := (√x)⁻¹ • wave (θ x)
  have L := P.left hu minim
  have R := P.right hu minim
  have bp : 0 ≤ B := le_max_of_le_left (sub_nonneg.mpr (minim a ⟨le_rfl,P.le⟩))
  have il : IntegrableOn l (Ioc 0 B) := L.density_integrable B
  have ir : IntegrableOn r (Ioc 0 B) := R.density_integrable B
  have bound := unbounded_density (d := fun s => l s + r s) bp (inv_nonneg.mpr (sqrt_nonneg p))
    (fun _ hx _ hy h => add_le_add (L.decreasing hx hy h) (R.decreasing hx hy h))
    (fun s _ => add_nonneg (L.density_pos s) (R.density_pos s))
    (il.add ir) (fun s _ => P.two_sides hu minim s)
  have iw {d : ℝ → ℝ} (hd : IntegrableOn d (Ioc 0 B)) :
      IntegrableOn (fun s => d s • wave s) (Ioc 0 B) := by
    refine hd.norm.mono' (hd.aestronglyMeasurable.smul wave_cont.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun x => by simp [norm_wave])
  simp only [add_smul] at bound
  rw [integral_add (iw il) (iw ir),
    L.integral_eq (le_max_left _ _),R.integral_eq (le_max_right _ _),
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le hu.1,← integral_of_le hu.2] at bound
  have cf : ContinuousOn f (Icc a b) :=
    (continuous_sqrt.continuousOn.inv₀ (fun _ hx => (sqrt_pos.mpr (P.xp hx)).ne')).smul
      (wave_cont.comp_continuousOn (fun x hx => (P.shift_der u x hx).continuousAt.continuousWithinAt))
  have add := integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc hu.1 (cf.mono (Icc_subset_Icc le_rfl hu.2)))
    (ContinuousOn.intervalIntegrable_of_Icc hu.2 (cf.mono (Icc_subset_Icc hu.1 le_rfl))) (μ := volume)
  rw [add,integral_of_le P.le, mul_comm,← div_eq_mul_inv] at bound
  exact bound


theorem compact_bound :
    ‖∫ x in Ioc a b, (√x)⁻¹ • wave (angle φ T x)‖ ≤ 2.78 / √p := by
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr P.le)
    (show ContinuousOn (angle φ T) (Icc a b) from
      fun x hx => (P.derivative x hx).continuousAt.continuousWithinAt)
  have he : (fun x => (√x)⁻¹ • wave (angle φ T x)) =
      (fun x => wave (angle φ T m) * ((√x)⁻¹ • wave (rise φ T m x))) := by
    funext x
    rw [mul_smul_comm]
    unfold wave rise
    rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,add_sub_cancel]
  rw [he,MeasureTheory.integral_const_mul,norm_mul,norm_wave,one_mul]
  exact P.shifted_bound hm (fun x hx => hmin hx)

end Phase

open Filter
open scoped Topology

/-- Karlin (19), including a possible stationary point and T = 0. -/
theorem oscillation_bound {φ v : ℝ → ℝ} {p T b : ℝ} (hb : 0 < b) (hp : 0 < p) (hT : 0 ≤ T)
    (der : ∀ x ∈ Ioc 0 b, HasDerivAt φ (v x) x) (mon : MonotoneOn v (Ioc 0 b))
    (low : ∀ x ∈ Ioc 0 b, p ≤ v x) :
    ‖∫ x in Ioc (0:ℝ) b, (√x)⁻¹ • wave (φ x + T/x)‖ ≤ 2.78 / √p := by
  let f (x : ℝ) := (√x)⁻¹ • wave (φ x + T/x)
  have base : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 0 b :=
    intervalIntegrable_rpow' (by norm_num)
  have hi : IntegrableOn f (Ioc 0 b) := by
    have H : ContinuousOn f (Ioc 0 b) := by
      have hφ : ContinuousOn φ (Ioc 0 b) := fun x hx =>
        (der x hx).continuousAt.continuousWithinAt
      exact (continuous_sqrt.continuousOn.inv₀ (fun _ hx => (sqrt_pos.mpr hx.1).ne')).smul
        (wave_cont.comp_continuousOn (hφ.add (continuousOn_const.div continuousOn_id
          (fun _ hx => hx.1.ne'))))
    refine base.1.mono' (H.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold f
    rw [norm_smul,norm_wave,mul_one,Real.norm_of_nonneg (by positivity),Real.rpow_neg hx.1.le,← Real.sqrt_eq_rpow]
  have cont := continuousOn_primitive_interval_left
    (a := 0) (b := b) (μ := volume) (f := f)
    (by rw [uIcc_of_le hb.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hi)
  rw [uIcc_of_le hb.le] at cont
  have lim : Tendsto (fun a => ∫ x in a..b, f x) (𝓝[>] 0) (𝓝 (∫ x in (0:ℝ)..b, f x)) :=
    (cont 0 ⟨le_rfl,hb.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb)] with x hx hy using ⟨le_of_lt hx,hy⟩)))
  rw [← integral_of_le hb.le]
  refine le_of_tendsto lim.norm ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb)] with a ha hab
  have sub : Icc a b ⊆ Ioc (0:ℝ) b := fun _ h => ⟨lt_of_lt_of_le ha h.1,h.2⟩
  have P : Phase φ v p T a b :=
    ⟨ha,hab,hp,hT,fun x hx => der x (sub hx),mon.mono sub,fun x hx => low x (sub hx)⟩
  rw [integral_of_le P.le]
  exact P.compact_bound

#print axioms oscillation_bound
end KiwiLean.R411.Oscillation
