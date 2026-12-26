import KiwiLean.R406.WideSides

/-! Passing the interior bound to the limiting profile gives a strict loss at its central maximum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


theorem Frame.impossible {g : ℂ → ℂ} {r L : ℝ → ℝ} {u : Filter ℝ} [u.NeBot]
    {ρ C K : ℝ} (P : Frame ρ C K) (d : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (rp : ∀ᶠ n in u, 0 < r n) (lp : ∀ᶠ n in u, 0 < L n)
    (cap : ∀ᶠ n in u, ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖g (r n*z)‖ ≤ exp (K*L n))
    (h : Profile g r L ρ C u) : False := by
  let A := C * cos (ρ*π)
  have bd (t : ℝ) (tp : 0 < t) (tb : t < P.b) :
      C * cos (ρ*(π-t)) ≤ roof A P.B P.D 0 t - P.ε := by
    have mem := line_mem tp (tb.trans P.bl) 0
    have lim := TendstoLocallyUniformlyOn.tendsto_at h mem
    simp only [shift_re,line_re,shift_im,line_im,neg_add_eq_sub,mul_zero,exp_zero,mul_one] at lim
    apply le_of_tendsto lim
    filter_upwards [rp,lp,cap,P.limit h] with n a b k j
    have E : Differentiable ℂ (values g (r n)) := by unfold values;fun_prop
    have B := barrier E (P.bl.le.trans (by norm_num)) (P.vertical b k)
      (P.horizontal axis a b j) (z:=line t 0) (by simp)
      (by rw [line_im,abs_neg,abs_of_pos tp];exact tb)
    have V := (mass_iff axis a b mem _).mp B
    simpa only [line_re,line_im,roof,neg_sq] using V
  have l : Continuous (fun t : ℝ => C * cos (ρ*(π-t))) := by fun_prop
  have v : Continuous (fun t : ℝ => roof A P.B P.D 0 t - P.ε) := by unfold roof;fun_prop
  have q := le_of_tendsto_of_tendsto (l.continuousWithinAt (x:=0) (s:=Ioi 0))
    (v.continuousWithinAt (x:=0) (s:=Ioi 0)) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds P.bp)] with t tp tb
      exact bd t tp tb)
  simp only [roof,sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,A] at q
  linarith [P.ep]

end Wide

theorem wide_contradiction {g : ℂ → ℂ} {r L : ℝ → ℝ} {u : Ultrafilter ℝ} {ρ C : ℝ}
    (d : Differentiable ℂ g) (rp : ∀ᶠ n in (u:Filter ℝ), 0 < r n)
    (big : Tendsto L (u:Filter ℝ) atTop)
    (cap : ∃ K : ℝ, 0<K ∧ ∀ᶠ n in (u:Filter ℝ), ∀ z : ℂ, ‖z‖ ≤ Real.exp 1 →
      ‖g (r n*z)‖ ≤ Real.exp (K*L n))
    (power : TendstoLocallyUniformlyOn (fun n z =>
      (log ‖g (-(r n:ℂ)*Complex.exp z)‖/L n + log ‖g (-(r n:ℂ)*Complex.exp (conj z))‖/L n))
      (fun z => C * exp (ρ*z.re) * cos (ρ*z.im)) (u:Filter ℝ) (Scaling.strip π))
    (lo : 1<ρ) (hi : ρ ≤ 3/2) (cp : 0<C)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t) : False := by
  obtain ⟨K,kp,h⟩ := cap
  obtain ⟨P⟩ := Wide.frame lo hi cp kp
  exact P.impossible d axis rp (big.eventually (eventually_gt_atTop 0)) h power

#print axioms wide_contradiction
end KiwiLean.R406
