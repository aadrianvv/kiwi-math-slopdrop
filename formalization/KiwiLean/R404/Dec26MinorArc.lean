import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-! A short positively oriented arc is determined continuously by its
unordered endpoints. A uniform **upper** width below π suffices: unlike
a separated-four-mark argument, the endpoints may coalesce. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set Filter Real
open scoped Topology
noncomputable section

private def turn (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ:ℂ))

private lemma turn_cont : Continuous turn := by
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma nonzero_sum {t : ℝ} (low : 0 ≤ t) (high : t < π) : (1:ℂ) + turn t ≠ 0 := by
  intro eq
  have re := congrArg Complex.re eq
  simp only [turn, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    Complex.add_re,Complex.one_re,Complex.zero_re] at re
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi low le_rfl high
  rw [Real.cos_pi] at h
  linarith

/-- Both the width and the positively oriented first endpoint converge;
the two points do not have to be distinguishable at the limit. -/
theorem minor_from_unordered {P X Y : ℕ → ℂ} {θ : ℕ → ℝ} {a b : ℂ} {C : ℝ}
    (ltπ : C < π) (bounds : ∀ᶠ n in atTop, 0 ≤ θ n ∧ θ n ≤ C)
    (unit : ∀ᶠ n in atTop, ‖P n‖=1)
    (pair : ∀ᶠ n in atTop, (X n=P n ∧ Y n=P n*Complex.exp (Complex.I*(θ n:ℂ))) ∨
      (Y n=P n ∧ X n=P n*Complex.exp (Complex.I*(θ n:ℂ))))
    (tx : Tendsto X atTop (𝓝 a)) (ty : Tendsto Y atTop (𝓝 b)) :
    ∃ t p, 0 ≤ t ∧ t ≤ C ∧ Tendsto θ atTop (𝓝 t) ∧ Tendsto P atTop (𝓝 p) := by
  have chord {p : ℂ} (pu : ‖p‖=1) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ C) :
      dist p (p*turn s) = 2*Real.sin (s/2) := by
    rw [dist_comm,dist_eq_norm,show p * turn s - p = p*(turn s-1) by ring,
      norm_mul,pu,one_mul,turn,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith only [s1,ltπ,Real.pi_pos])))
  let t := 2*Real.arcsin (dist a b / 2)
  have ht : Tendsto θ atTop (𝓝 t) := by
    have hc : Continuous (fun x : ℝ => 2 * Real.arcsin (x/2)) :=
      continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const 2))
    apply (hc.continuousAt.tendsto.comp (tx.dist ty)).congr'
    filter_upwards [bounds,unit,pair] with n ok pu pq
    change 2*Real.arcsin (dist (X n) (Y n) / 2) = θ n
    have gap : dist (X n) (Y n) = 2 * Real.sin (θ n/2) := by
      rcases pq with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl,hr]; exact chord pu ok.1 ok.2
      rw [hr,hl,dist_comm]; exact chord pu ok.1 ok.2
    rw [gap,show 2*Real.sin (θ n/2)/2=Real.sin (θ n/2) by ring,
      Real.arcsin_sin (by linarith only [Real.pi_pos,ok.1]) (by linarith only [ltπ,ok.2])]
    ring
  have t0 : 0 ≤ t := ge_of_tendsto ht (bounds.mono fun _ h => h.1)
  have t1 : t ≤ C := le_of_tendsto ht (bounds.mono fun _ h => h.2)
  refine ⟨t,(a+b)/(1+turn t),t0,t1,ht,?_⟩
  have sol := (tx.add ty).div (tendsto_const_nhds.add (turn_cont.continuousAt.tendsto.comp ht))
    (nonzero_sum t0 (lt_of_le_of_lt t1 ltπ))
  apply sol.congr'
  filter_upwards [bounds,pair] with n ok xy
  have den := nonzero_sum ok.1 (lt_of_le_of_lt ok.2 ltπ)
  apply (div_eq_iff den).mpr
  rcases xy with ⟨h,j⟩|⟨h,j⟩ <;> change X n + Y n = P n * (1+turn (θ n)) <;>
    rw [h,j] <;> unfold turn <;> ring

#print axioms minor_from_unordered
end
end KiwiLean.R404.Triangular.Drive.ArcRead
