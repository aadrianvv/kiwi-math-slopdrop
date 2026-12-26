import KiwiLean.R405.SeparateGerms

/-! # R405: transition functions of primitive power charts

Two primitive parametrizations with the same local image, expressed in the same
ambient first-coordinate chart, differ by a rotation by a root of unity. Conversely
if there is no such rotation their images have isolated intersection. The proof
does not assume nonsingularity of the image curve. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- An injective chart has no nontrivial rotational stabilizer of the second germ
among the rotations which preserve its first coordinate. -/
theorem rotation_trivial_of_chart_injective {b : ℕ} {g : ℂ → ℂ}
    {r : ℝ} (hr : 0<r) (hi : InjOn (fun t : ℂ => (t^b,g t)) (Metric.ball 0 r))
    {α : ℂ} (ha : α^b=1) (hg : (fun t => g (α*t)) =ᶠ[𝓝 0] g) : α=1 := by
  have H : Tendsto (fun z : ℂ => α*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ((by fun_prop : Continuous (fun z : ℂ => α*z)).tendsto 0)
  have he : ∀ᶠ z : ℂ in 𝓝 0, α*z=z := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr, H (Metric.ball_mem_nhds 0 hr), hg]
      with z hz hz' hgz
    apply hi hz' hz
    exact Prod.ext (by change (α*z)^b=z^b; rw [mul_pow,ha,one_mul]) hgz
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z≠0 := self_mem_nhdsWithin
  obtain ⟨z, hz, heq⟩ := (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact mul_right_cancel₀ hz (heq.trans (one_mul _).symm)

/-- Degree divisibility forced by common-cover equality and injectivity of one chart.
The order of a primitive root of the other power is used rather than any assumed
multiplicity of the ambient singular curve. -/
theorem chart_divides_of_pullback {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} {u v : ℂ} (hv : v ≠ 0)
    {r : ℝ} (hr : 0<r) (hi : InjOn (fun t : ℂ => (t^b,g t)) (Metric.ball 0 r))
    (h : (fun z : ℂ => f (u*z^b)) =ᶠ[𝓝 0] (fun z => g (v*z^a))) : b∣a := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / b)
  have hξ : IsPrimitiveRoot ξ b := Complex.isPrimitiveRoot_exp b hb.ne'
  apply hξ.dvd_of_pow_eq_one
  have hh : (ξ^a)^b=1 := by rw [← pow_mul,Nat.mul_comm, pow_mul,hξ.pow_eq_one,one_pow]
  apply rotation_trivial_of_chart_injective hr hi hh
  rw [← scaled_power_nhds_zero hv ha]
  change ∀ᶠ z in 𝓝 (0:ℂ), g (ξ^a * (v*z^a))=g (v*z^a)
  have hT : Tendsto (fun z : ℂ => ξ*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ((by fun_prop : Continuous (fun z : ℂ => ξ*z)).tendsto 0)
  filter_upwards [h,h.comp_tendsto hT] with z h1 h2
  change f (u*(ξ*z)^b)=g (v*(ξ*z)^a) at h2
  change f (u*z^b)=g (v*z^a) at h1
  rw [mul_pow, hξ.pow_eq_one, one_mul, mul_pow] at h2
  simpa only [mul_left_comm] using h2.symm.trans h1

/-- If two primitive monomial charts do not meet only at their centers, they have
the same multiplicity and an explicit invertible analytic transition z ↦ ζ*z. -/
theorem primitive_chart_transition_or_separation {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (hi : InjOn (fun z : ℂ => (z^a,f z)) (Metric.ball 0 r))
    (hj : InjOn (fun z : ℂ => (z^b,g z)) (Metric.ball 0 s)) :
    (a=b ∧ ∃ ζ : ℂ, ζ^a=1 ∧ f =ᶠ[𝓝 0] fun z => g (ζ*z)) ∨
    (∃ d : ℝ, 0<d ∧ ∀ x y : ℂ, ‖x‖<d → x^a=y^b → f x=g y → x=0 ∧ y=0) := by
  classical
  by_cases H : ∃ ζ : ℂ, ζ^b=1 ∧
    (fun z : ℂ => f (z^b)) =ᶠ[𝓝 0] (fun z => g (ζ*z^a))
  · obtain ⟨ζ,hζ,H⟩ := H
    have hz : ζ ≠ 0 := by
      intro he
      simp [he,zero_pow hb.ne'] at hζ
    have H' : (fun z : ℂ => f (1*z^b)) =ᶠ[𝓝 0] (fun z => g (ζ*z^a)) := by simpa using H
    have hba := chart_divides_of_pullback ha hb hz hs hj H'
    have hab := chart_divides_of_pullback hb ha one_ne_zero hr hi H'.symm
    obtain rfl : a=b := Nat.dvd_antisymm hab hba
    left
    refine ⟨rfl,ζ,hζ,?_⟩
    rw [← power_nhds_zero ha]
    exact H
  · right
    exact distinct_chart_germs_separate ha hb hf hg (fun ζ hζ he => H ⟨ζ,hζ,he⟩)

#print axioms primitive_chart_transition_or_separation
end KiwiLean.R405
