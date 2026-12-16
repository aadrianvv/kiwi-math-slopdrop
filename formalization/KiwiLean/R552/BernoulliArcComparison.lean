import KiwiLean.R552.BernoulliFourier
import KiwiLean.R552.BernoulliCentralAtom

/-! # Exact circle comparison from inner-arc and outer-arc bounds -/

set_option autoImplicit false

open Set Finset Polynomial intervalIntegral
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

theorem continuous_unitPhase : Continuous unitPhase := by
  unfold unitPhase
  fun_prop

theorem continuous_bernoulliCF (s : Multiset ℝ) : Continuous (bernoulliCF s) := by
  unfold bernoulliCF
  simpa only [eval_map,Function.comp_def] using
    ((bernoulliPGF s).map Complex.ofRealHom).continuous.comp continuous_unitPhase

theorem norm_bernoulliCF_le_one {s : Multiset ℝ}
    (hs : ∀ p ∈ s, 0 ≤ p ∧ p ≤ 1) (θ : ℝ) :
    ‖bernoulliCF s θ‖ ≤ 1 := by
  have H : 0 ≤ bernoulliVariance s := by
    unfold bernoulliVariance
    refine Multiset.sum_nonneg fun c hc => ?_
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
    exact mul_nonneg (hs p hp).1 (sub_nonneg.mpr (hs p hp).2)
  exact (norm_bernoulliCF_le s θ).trans (Real.exp_le_one_iff.mpr (by
    linarith only [mul_nonneg H (sq_nonneg (Real.sin (θ/2)))]))

theorem norm_unitPhase_sub_one_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖unitPhase θ-1‖ ≤ 2*|θ| := by
  have H : ‖(θ:ℂ)*Complex.I‖ = |θ| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simpa only [unitPhase,H] using Complex.norm_exp_sub_one_le (H.trans_le hθ)

theorem weighted_integral_bound {F : ℝ → ℂ} (hF : Continuous F)
    {ρ A B : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ Real.pi) (hB : 0 ≤ B)
    (hInner : ∀ θ, |θ| ≤ ρ → ‖F θ‖ ≤ A)
    (hTail : ∀ θ, ρ ≤ |θ| → |θ| ≤ Real.pi → ‖F θ‖ ≤ B) :
    ‖∫ θ in -Real.pi..Real.pi, F θ‖ ≤ 2*ρ*A+2*Real.pi*B := by
  have hL : -Real.pi ≤ -ρ := by linarith only [hρ']
  have hC : -ρ ≤ ρ := by linarith only [hρ]
  have hA₁ : ‖∫ θ in (-Real.pi)..(-ρ), F θ‖ ≤ B*(Real.pi-ρ) := by
    have H := norm_integral_le_of_norm_le_const (C := B) (a := -Real.pi) (b := -ρ)
      (f := F) (by
        intro θ hθ
        rw [uIoc_of_le hL] at hθ
        have hθ' : |θ| = -θ := abs_of_nonpos (by linarith only [hθ.2,hρ])
        apply hTail
        · rw [hθ']; linarith only [hθ.2]
        · rw [hθ']; linarith only [hθ.1])
    rw [show -ρ-(-Real.pi)=Real.pi-ρ by ring,abs_of_nonneg (sub_nonneg.mpr hρ')] at H
    exact H
  have hA₂ : ‖∫ θ in -ρ..ρ, F θ‖ ≤ A*(2*ρ) := by
    have H := norm_integral_le_of_norm_le_const (C := A) (a := -ρ) (b := ρ)
      (f := F) (by
        intro θ hθ
        rw [uIoc_of_le hC] at hθ
        exact hInner θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩))
    rw [show ρ-(-ρ)=2*ρ by ring,abs_of_nonneg (by positivity : 0 ≤ 2*ρ)] at H
    exact H
  have hA₃ : ‖∫ θ in ρ..Real.pi, F θ‖ ≤ B*(Real.pi-ρ) := by
    have H := norm_integral_le_of_norm_le_const (C := B) (a := ρ) (b := Real.pi)
      (f := F) (by
        intro θ hθ
        rw [uIoc_of_le hρ'] at hθ
        have hθ' : |θ| = θ := abs_of_nonneg (hρ.trans hθ.1.le)
        exact hTail θ (by rw [hθ']; exact hθ.1.le) (by rw [hθ']; exact hθ.2))
    rwa [abs_of_nonneg (sub_nonneg.mpr hρ')] at H
  rw [← integral_add_adjacent_intervals (hF.intervalIntegrable (-Real.pi) ρ) (hF.intervalIntegrable ρ Real.pi),
    ← integral_add_adjacent_intervals (hF.intervalIntegrable (-Real.pi) (-ρ)) (hF.intervalIntegrable (-ρ) ρ)]
  calc
    _ ≤ ‖(∫ θ in (-Real.pi)..(-ρ), F θ)+(∫ θ in -ρ..ρ, F θ)‖+‖∫ θ in ρ..Real.pi, F θ‖ :=
      norm_add_le _ _
    _ ≤ (‖∫ θ in (-Real.pi)..(-ρ), F θ‖+‖∫ θ in -ρ..ρ, F θ‖)+‖∫ θ in ρ..Real.pi, F θ‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ (B*(Real.pi-ρ)+A*(2*ρ))+B*(Real.pi-ρ) := add_le_add (add_le_add hA₁ hA₂) hA₃
    _ ≤ _ := by linarith only [mul_nonneg hB hρ]

theorem bernoulli_coeff_lt_of_arc (P Q : Multiset ℝ) (k : ℕ) {r ρ A B : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ Real.pi) (hB : 0 ≤ B)
    (hInner : ∀ θ, |θ| ≤ ρ → ‖(r:ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)‖ ≤ A)
    (hTail : ∀ θ, ρ ≤ |θ| → |θ| ≤ Real.pi →
      ‖(r:ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)‖ ≤ B)
    (hGap : 2*ρ*A+2*Real.pi*B < 2*Real.pi*(1-r)*(bernoulliPGF Q).coeff k) :
    r*(bernoulliPGF P).coeff k < (bernoulliPGF Q).coeff k := by
  let ψ (θ : ℝ) := Complex.exp (-(k:ℂ)*Complex.I*(θ:ℂ))
  let F (θ : ℝ) := (r:ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)*ψ θ
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ₁ (θ : ℝ) : ‖ψ θ‖ = 1 := by
    simp [ψ,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hF : Continuous F :=
    (continuous_const.mul ((continuous_bernoulliCF Q).sub (continuous_bernoulliCF P))).mul hψ
  have hF' (θ : ℝ) : ‖F θ‖ = ‖(r:ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)‖ := by
    dsimp only [F]
    rw [norm_mul,hψ₁,mul_one]
  have H := weighted_integral_bound hF hρ hρ' hB
    (fun θ hθ => (hF' θ).trans_le (hInner θ hθ))
    (fun θ hθ hθ' => (hF' θ).trans_le (hTail θ hθ hθ'))
  have hI : (∫ θ in -Real.pi..Real.pi, F θ) =
      (↑(2*Real.pi*(r*((bernoulliPGF Q).coeff k-(bernoulliPGF P).coeff k))):ℂ) := by
    have hC (s : Multiset ℝ) :
        (∫ θ in -Real.pi..Real.pi, bernoulliCF s θ*ψ θ) =
          ((2*Real.pi:ℝ):ℂ)*((bernoulliPGF s).coeff k:ℂ) := coeff_eq_circle_integral _ k
    have hJ (s : Multiset ℝ) :
        IntervalIntegrable (fun θ => bernoulliCF s θ*ψ θ) MeasureTheory.volume (-Real.pi) Real.pi :=
      ((continuous_bernoulliCF s).mul hψ).intervalIntegrable _ _
    simp only [F,mul_assoc,sub_mul]
    rw [integral_const_mul,integral_sub (hJ Q) (hJ P),hC Q,hC P]
    push_cast
    ring
  rw [hI,Complex.norm_real,Real.norm_eq_abs] at H
  have H' := (le_abs_self (- (2*Real.pi*(r*((bernoulliPGF Q).coeff k-(bernoulliPGF P).coeff k))))).trans
    (by simpa only [abs_neg] using H)
  have h0 := lt_of_le_of_lt H' hGap
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*Real.pi)
  linarith only [h0]

#print axioms bernoulli_coeff_lt_of_arc
end KiwiLean.R552

