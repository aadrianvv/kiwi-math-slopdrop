import DiscSliceL2Approximation
import DiscLogL2Bound

namespace KiwiLean.P3a
open MeasureTheory AddCircle Filter
open scoped BigOperators Topology

theorem DiscSeries.div_const {L : ℂ→ℂ} {b : ℕ→ℂ} (h : DiscSeries L b) (d : ℂ) :
    DiscSeries (fun z => L z/d) (fun n => b n/d) := by
  intro z hz
  have H := h z hz
  refine ⟨?_,?_⟩
  · have H' := H.1.mul_right ‖d⁻¹‖
    apply H'.congr
    intro n
    rw [←norm_mul]
    congr 1
    dsimp only
    rw [div_eq_mul_inv]
    ring
  · have H' := H.2.mul_right d⁻¹
    rw [←div_eq_mul_inv] at H'
    have hc : (fun n => (b n/d)*z^n) = (fun n => b n*z^n*d⁻¹) := by
      funext n
      rw [div_eq_mul_inv]
      ring
    rw [hc]
    exact H'

theorem normalized_disc_test_radius (L : ℂ→ℂ) (r₀ K D : ℝ)
    (hr₀ : r₀<1) (hK : 0≤K) (hD : 0≤D)
    (hRe : ∀ z, r₀≤‖z‖ → ‖z‖<1 → |(L z).re|≤K+D*Real.log ((1-‖z‖)⁻¹)) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
      ∃ r : ℝ, 0≤r ∧ r<1 ∧
        (∀ z, ‖z‖=r → |(L z).re|≤C*Real.log ((X:ℝ)+1)) ∧
        ∀ n : ℕ, n≤X → (1/4:ℝ)≤r^(2*n) := by
  let δ := min (1-r₀) (1/2)
  have hδ : 0<δ := lt_min (sub_pos.mpr hr₀) (by norm_num)
  have hδh : δ≤1/2 := min_le_right _ _
  have hδr : δ≤1-r₀ := min_le_left _ _
  have hlogδ : 0≤Real.log δ⁻¹ := Real.log_nonneg (by apply (one_le_inv₀ hδ).mpr; linarith)
  let A := K+D*Real.log δ⁻¹
  have hA : 0≤A := by positivity
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let C := A/Real.log 2+D+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro X hX
  let E : ℝ := (X:ℝ)+1
  let r := 1-δ/E
  have hE : 2≤E := by
    have H : (1:ℝ)≤X := by exact_mod_cast hX
    change (2:ℝ)≤(X:ℝ)+1
    linarith only [H]
  have hE0 : 0<E := by linarith
  have hδE : δ/E≤δ := div_le_self hδ.le (by linarith)
  have hr : 0≤r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; exact sub_lt_self _ (div_pos hδ hE0)
  have hrr : r₀≤r := by dsimp [r]; linarith
  have hGap : (1-r)⁻¹ = E*δ⁻¹ := by
    have H : 1-r=δ/E := by dsimp [r]; ring
    rw [H,inv_div,div_eq_mul_inv]
  refine ⟨r,hr,hr1,?_ ,?_⟩
  · intro z hz
    have H := hRe z (hz.symm ▸ hrr) (hz.symm ▸ hr1)
    rw [hz,hGap,Real.log_mul hE0.ne' (inv_ne_zero hδ.ne')] at H
    change |(L z).re| ≤ C*Real.log E
    have hlogs : Real.log 2≤Real.log E := Real.log_le_log (by norm_num) hE
    have Hp := mul_le_mul_of_nonneg_left hlogs (show 0≤A/Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ h2.ne'] at Hp
    have he := h2.le.trans hlogs
    dsimp [C,A] at *
    nlinarith only [H,Hp,he]
  · intro n hn
    have hBern := one_add_mul_le_pow (a:=-(δ/E)) (show (-2:ℝ)≤-(δ/E) by linarith) n
    have he : (n:ℝ)*(δ/E)≤δ := by
      rw [←mul_div_assoc,div_le_iff₀ hE0,mul_comm δ E]
      exact mul_le_mul_of_nonneg_right (by
        change (n:ℝ)≤(X:ℝ)+1
        have H : (n:ℝ)≤X := by exact_mod_cast hn
        linarith) hδ.le
    change 1 + (n:ℝ)*(-(δ/E))≤r^n at hBern
    have H : (1/2:ℝ)≤r^n := by linarith
    rw [Nat.mul_comm 2 n,pow_mul]
    nlinarith

#print axioms normalized_disc_test_radius
end KiwiLean.P3a
