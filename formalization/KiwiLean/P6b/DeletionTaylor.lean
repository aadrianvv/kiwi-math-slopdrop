import Mathlib

/-! P6b §3. Moving-center Taylor normalization, independent of graph APIs.
Relations scaled as in DeletionDensity.lean. Both densities may vary, so
plain differentiability at the common limit is not assumed to suffice. -/
namespace KiwiLean.P6b.Deletion
open Filter
open scoped Topology
noncomputable section

def normalizer (C H : ℝ → ℝ) (α n x : ℝ) : ℝ :=
  C x * n^α * Real.exp (-n*H x)

def deletionFactor (H : ℝ → ℝ) (H' p z : ℝ) : ℝ :=
  Real.exp (-H p - 2*H'*(z-p))

/-- The diagonal correction d can vary (2 or 4 for two deletions).
The variable r is the sum of *original* closed nondegrees. -/
theorem step_gap {n c x y r d : ℝ} (hn : 0 < n) (hm : 0 < n-c)
    (he : (n-c)^2*y + 2*r = n^2*x+d) :
    (n-c)*(y-x) =
      2*c*x - 2*(r/n) + (c^2*x-2*c*(r/n))/(n-c) + d/(n-c) := by
  have hz : n*(r/n) = r := by field_simp
  have hi : (n-c)*(y-x) - (2*c*x-2*(r/n)) = (c^2*x-2*c*(r/n)+d)/(n-c) := by
    apply (eq_div_iff hm.ne').mpr
    linear_combination he + 2*hz
  rw [add_div] at hi
  linarith only [hi]

private theorem remaining_top {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) (c : ℝ) :
    Tendsto (fun i ↦ n i-c) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hn.eventually (eventually_ge_atTop (b+c))] with i hi
  exact le_sub_iff_add_le.mpr hi

theorem step_limits {n x y r d : ℕ → ℝ} {p z c : ℝ}
    (hn : Tendsto n atTop atTop)
    (hx : Tendsto x atTop (𝓝 p))
    (hr : Tendsto (fun i ↦ r i/n i) atTop (𝓝 z))
    (hd₀ : ∀ᶠ i in atTop, 0 ≤ d i) (hd₄ : ∀ᶠ i in atTop, d i ≤ 4)
    (he : ∀ᶠ i in atTop, (n i-c)^2*y i + 2*r i = (n i)^2*x i + d i) :
    Tendsto y atTop (𝓝 p) ∧
    Tendsto (fun i ↦ (n i-c)*(y i-x i)) atTop (𝓝 (2*c*p-2*z)) := by
  have hm := remaining_top hn c
  have hd := tendsto_bdd_div_atTop_nhds_zero hd₀ hd₄ hm
  have h₁ := (hx.const_mul (2*c)).sub (hr.const_mul 2)
  have h₂ := (hx.const_mul (c^2)).sub (hr.const_mul (2*c))
  have h₃ := (h₁.add (h₂.div_atTop hm)).add hd
  rw [add_zero,add_zero] at h₃
  have hδ : Tendsto (fun i ↦ (n i-c)*(y i-x i)) atTop (𝓝 (2*c*p-2*z)) := by
    refine h₃.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0),he] with i hni hmi hi
    exact (step_gap hni hmi hi).symm
  have hy := hx.add (hδ.div_atTop hm)
  rw [add_zero] at hy
  refine ⟨hy.congr' ?_,hδ⟩
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  change 0 < n i-c at hi
  change x i + (n i-c)*(y i-x i)/(n i-c) = y i
  rw [mul_div_cancel_left₀ _ hi.ne']
  ring

/-- Two independently moving arguments. When they agree, the actual
Taylor error and its totalized quotient both vanish identically. -/
theorem moving_taylor {H : ℝ → ℝ} {p H' δ : ℝ} {m x y : ℕ → ℝ}
    (hH : HasStrictDerivAt H H' p)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p))
    (hδ : Tendsto (fun i ↦ m i*(y i-x i)) atTop (𝓝 δ)) :
    Tendsto (fun i ↦ m i*(H (y i)-H (x i))) atTop (𝓝 (δ*H')) := by
  let R (i : ℕ) := (H (y i)-H (x i)-(y i-x i)*H')/(y i-x i)
  have hpair : Tendsto (fun i ↦ (y i,x i)) atTop (𝓝 (p,p)) := hy.prodMk_nhds hx
  have hder : HasDerivAtFilter H H' (𝓝 (p,p)) := hH
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ((hasDerivAtFilter_iff_tendsto.mp hder).comp hpair).congr' ?_
    filter_upwards with i
    change ‖y i-x i‖⁻¹ * ‖H (y i)-H (x i)-(y i-x i) • H'‖ = ‖R i‖
    unfold R
    rw [smul_eq_mul,norm_div,div_eq_mul_inv,mul_comm]
  have hD := hδ.mul (hR.add_const H')
  rw [zero_add] at hD
  refine hD.congr' ?_
  filter_upwards with i
  by_cases h : y i = x i
  · simp [R,h]
  · have hne := sub_ne_zero.mpr h
    unfold R
    field_simp
    ring

theorem normalizer_div {C H : ℝ → ℝ} {α n c x y : ℝ}
    (hn : 0 < n) (hm : 0 < n-c) :
    normalizer C H α n x / normalizer C H α (n-c) y =
      C x / C y * (n/(n-c))^α *
        Real.exp (-c*H x + (n-c)*(H y-H x)) := by
  have ha : -c*H x + (n-c)*(H y-H x) = -n*H x - (-(n-c)*H y) := by ring
  unfold normalizer
  rw [ha,Real.exp_sub,Real.div_rpow hn.le hm.le,div_mul_div_comm,div_mul_div_comm]

/-- Joint finite-perturbation normalization for one or two deletions.
The scale c is fixed; d may vary arbitrarily inside [0,4]. -/
theorem normalizer_limit {C H : ℝ → ℝ} {α H' p c z : ℝ}
    {n x y r d : ℕ → ℝ}
    (hC : ContinuousAt C p) (hCp : C p ≠ 0) (hH : HasStrictDerivAt H H' p)
    (hn : Tendsto n atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hr : Tendsto (fun i ↦ r i/n i) atTop (𝓝 z))
    (hd₀ : ∀ᶠ i in atTop, 0 ≤ d i) (hd₄ : ∀ᶠ i in atTop, d i ≤ 4)
    (he : ∀ᶠ i in atTop, (n i-c)^2*y i + 2*r i = (n i)^2*x i+d i) :
    Tendsto (fun i ↦ normalizer C H α (n i) (x i) /
      normalizer C H α (n i-c) (y i)) atTop
      (𝓝 (Real.exp (-c*H p + (2*c*p-2*z)*H'))) := by
  have hm := remaining_top hn c
  obtain ⟨hy,hδ⟩ := step_limits hn hx hr hd₀ hd₄ he
  have hscale : Tendsto (fun i ↦ n i/(n i-c)) atTop (𝓝 1) := by
    have hh := (hm.const_div_atTop c).const_add 1
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < n i-c at hi
    change 1 + c/(n i-c) = n i/(n i-c)
    field_simp
    ring
  have hp := hscale.rpow_const (p := α) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  have hco := (hC.tendsto.comp hx).div (hC.tendsto.comp hy) hCp
  rw [div_self hCp] at hco
  have ht := moving_taylor (m := fun i ↦ n i-c) hH hx hy hδ
  have hval := hH.hasDerivAt.continuousAt.tendsto.comp hx
  have hexp := ((hval.const_mul (-c)).add ht).rexp
  have hall := (hco.mul hp).mul hexp
  rw [one_mul,one_mul] at hall
  refine hall.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with i hni hmi
  exact (normalizer_div hni hmi).symm

#print axioms step_limits
#print axioms moving_taylor
#print axioms normalizer_limit
end
end KiwiLean.P6b.Deletion
