import KiwiLean.R404.Dec24ShapeConditionalFisher

/-! K1613, Eq. (6): exact cancellation of the powers at the one-mass
conditioning step. A cap tail at the *unconditional* arm scale yields a
uniform exponential at the true conditional law (half the exponent). -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical Real ProbabilityTheory
open RectangleCrossing

theorem conditional_radius_sqrt_cancel {r D C l x a d : ℝ} (rp : 0<r) (d0 : 0≤D) (c0 : 0≤C) (lp : 0<l) :
    Real.sqrt (4*(D*r^(-(a+2*d)))*(C*r^(-a)*Real.exp (-x))) / (l*r^(-(a+d))) =
      Real.sqrt (4*D*C)/l * Real.exp (-(x/2)) := by
  let z := r^(-(a+d))
  let t := Real.exp (-(x/2))
  have zp : 0<z := Real.rpow_pos_of_pos rp _
  have tp : 0<t := Real.exp_pos _
  have rwpow : r^(-(a+2*d))*r^(-a) = z*z := by
    dsimp [z]; rw [← Real.rpow_add rp,← Real.rpow_add rp]; congr 1; ring
  have rwexp : Real.exp (-x) = t*t := by dsimp [t]; rw [← Real.exp_add]; congr 1; ring
  have pos : 0 ≤ 4*D*C := by positivity
  have rad : 4*(D*r^(-(a+2*d)))*(C*r^(-a)*Real.exp (-x)) = (4*D*C)*(z*t)^2 := by
    rw [rwexp]; calc
      _ = (4*D*C)*(r^(-(a+2*d))*r^(-a))*(t*t) := by ring
      _ = _ := by rw [rwpow]; ring
  rw [rad,Real.sqrt_mul pos,Real.sqrt_sq (mul_pos zp tp).le]
  change Real.sqrt _*(z*t)/(l*z) = Real.sqrt _/l*t
  field_simp [lp.ne',zp.ne']

theorem conditional_radius_exponential_from_capped {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ B > 0, ∃ D > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0:ℝ) 1, ε ≤ (p:ℝ) → ε ≤ 1-(p:ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ J : ℕ, 4*s ≤ J → ∀ (n : ℕ) {l C x : ℝ},
        let r := ((4*s : ℕ):ℝ)
        let M := ⌈B*r^volumeExponent⌉₊
        0<l → 0≤C → l*r^(-(armExponent+volumeExponent)) ≤ fullVolumeMass p n →
        (siteLaw p).real {ω | (J:ℝ≥0∞)≤clusterRadius ω ∧ (n:ℕ∞)≤clusterVolume ω ∧
          clusterVolume ω≤((n+M:ℕ):ℕ∞)} ≤ C*r^(-armExponent)*Real.exp (-x) →
        ((siteLaw p)[| {ω | clusterVolume ω=(n:ℕ∞)}]).real {ω | (J:ℝ≥0∞)≤clusterRadius ω} ≤
          Real.sqrt (4*D*C)/l * Real.exp (-(x/2)) := by
  obtain ⟨B,b,D,d,h⟩ := conditional_radius_under_actual_fisher ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  refine ⟨B,b,D,d,?_⟩
  intro s sp sides p hp hp' H J jr n l C x r M lp c0 mass capped
  have rp : 0<r := by change (0:ℝ)<((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  exact (h sp sides p hp hp' H J jr n (mul_pos lp (Real.rpow_pos_of_pos rp _)) mass capped).trans_eq
    (conditional_radius_sqrt_cancel rp d.le c0 lp)

#print axioms conditional_radius_exponential_from_capped
end KiwiLean.R404.Triangular
end
