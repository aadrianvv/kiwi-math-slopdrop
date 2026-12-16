import KiwiLean.R404.TriangularSpatialMomentLimit
import KiwiLean.R404.TriangularArmTranslation

/-! R404 §3 spatial domination: an ordinary origin-radius upper bound up
to any positive near-critical physical fraction suffices up to the
entire fixed-volume cutoff. The upper event must include infinite
clusters, unlike the independent finite tail used to remove K. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

/-- All-cluster origin arm upper bound at a physical scale window. -/
def SpatialOriginArmWindow {σ : Type*} {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (d A : ℝ) : Prop :=
  ∀ j, ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, 0 < L → (L : ℝ) ≤ d*R →
    (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L : ℝ)^(-armExponent)

theorem SpatialOriginArmWindow.of_fullPlaneArm {σ : Type*} {lam : ℝ}
    {P : σ → NearCriticalSpatialPath lam} {d A : ℝ}
    (h : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, 0 < L → (L : ℝ) ≤ d*R →
      (siteLaw ((P j).p R)).real (fullPlaneArm 0 L) ≤ A*(L : ℝ)^(-armExponent)) :
    SpatialOriginArmWindow P d A := by
  intro j
  filter_upwards [h j] with R hn L hp hL
  simpa only [origin_fullPlaneArm_eq_radius hp] using hn L hp hL

theorem SpatialOriginArmWindow.extend {σ : Type*} {lam : ℝ}
    {P : σ → NearCriticalSpatialPath lam} {d A : ℝ} (h : SpatialOriginArmWindow P d A)
    (hd : 0 < d) (hA : 0 ≤ A) (u : ℝ) :
    ∃ B ≥ 0, SpatialOriginArmWindow P u B := by
  let X := max 1 (2*u/d)
  have hX : 1 ≤ X := le_max_left _ _
  have hx : 0 < X := zero_lt_one.trans_le hX
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  have hAX : A ≤ A*X^armExponent :=
    le_mul_of_one_le_right hA (Real.one_le_rpow hX ha)
  refine ⟨A*X^armExponent, by positivity, ?_⟩
  intro j
  filter_upwards [h j, eventually_ge_atTop (2/d)] with R hR hRd L hLp hL
  have hR₀ : 0 < R := (div_pos (by norm_num) hd).trans_le hRd
  have hLarge : 2 ≤ d*R := by have H := (div_le_iff₀ hd).mp hRd; linarith only [H]
  have hLp' : 0 < (L : ℝ) := by exact_mod_cast hLp
  by_cases hLd : (L : ℝ) ≤ d*R
  · exact (hR L hLp hLd).trans (mul_le_mul_of_nonneg_right hAX (by positivity))
  · let t := ⌊d*R⌋₊
    have hut : (t : ℝ) ≤ d*R := Nat.floor_le (by positivity)
    have hlt : d*R < (t : ℝ)+1 := Nat.lt_floor_add_one _
    have ht : d*R/2 ≤ (t : ℝ) := by linarith only [hlt,hLarge]
    have htp : 0 < (t : ℝ) := by linarith only [ht,hLarge]
    have htNat : 0 < t := by exact_mod_cast htp
    have htu : t ≤ L := by
      exact_mod_cast (hut.trans (le_of_not_ge hLd))
    have hScale : (L : ℝ) ≤ X*(t : ℝ) := by
      calc
        _ ≤ u*R := hL
        _ = (2*u/d)*(d*R/2) := by field_simp [hd.ne']
        _ ≤ X*(d*R/2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left ht hx.le
    have H := Real.rpow_le_rpow_of_nonpos hLp' hScale (neg_nonpos.mpr ha)
    have H' := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hx.le armExponent)
    rw [Real.mul_rpow hx.le htp.le, ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel,
      Real.rpow_zero, one_mul] at H'
    have hSub : {ω : Config | (L : ℝ≥0∞) ≤ clusterRadius ω} ⊆
        {ω | (t : ℝ≥0∞) ≤ clusterRadius ω} := by
      intro ω hw
      exact (show (t : ℝ≥0∞) ≤ (L : ℝ≥0∞) by exact_mod_cast htu).trans hw
    exact (measureReal_mono hSub).trans ((hR t htNat hut).trans
      ((mul_le_mul_of_nonneg_left H' hA).trans_eq (by ring)))

theorem SpatialOriginArmWindow.cutoffMajorant {σ : Type*} {lam : ℝ}
    {P : σ → NearCriticalSpatialPath lam} {d A : ℝ} (h : SpatialOriginArmWindow P d A)
    (hd : 0 < d) (hA : 0 ≤ A) (Kcut : ℝ) :
    ∃ B ≥ 0, ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L : ℝ) ≤ (euclideanCutoffBoxScale Kcut*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ B*(L : ℝ)^(-armExponent) := by
  obtain ⟨B,hB,H⟩ := h.extend hd hA (euclideanCutoffBoxScale Kcut/2)
  exact ⟨B,hB,fun j => (H j).mono (fun R h L hp hL =>
    h L hp (hL.trans_eq (by ring)))⟩

#print axioms SpatialOriginArmWindow.extend
#print axioms SpatialOriginArmWindow.cutoffMajorant

end KiwiLean.R404.Triangular
