import KiwiLean.R404.Dec24ShapeActualRadiusDifferences

/-! K1613, §4: Fisher Fourier bounds + the true unconditional mass-window
tail + the scalar local denominator imply a tail after conditioning on
one exact mass. The buffer length is fixed by the base scale, independent
of both the outer radius and the conditioning mass. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical Real BigOperators Topology ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem conditional_radius_under_actual_fisher {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ B > 0, ∃ D > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ J : ℕ, 4*s ≤ J → ∀ (n : ℕ) {L Y : ℝ},
        let r := ((4*s : ℕ):ℝ)
        let M := ⌈B*r^volumeExponent⌉₊
        let G := D*r^(-(armExponent+2*volumeExponent))
        0 < L → L ≤ fullVolumeMass p n →
        (siteLaw p).real {ω | (J:ℝ≥0∞) ≤ clusterRadius ω ∧
          (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≤ ((n+M:ℕ):ℕ∞)} ≤ Y →
        ((siteLaw p)[| {ω | clusterVolume ω = (n:ℕ∞)}]).real {ω | (J:ℝ≥0∞) ≤ clusterRadius ω}
          ≤ Real.sqrt (4*G*Y)/L := by
  obtain ⟨E,hE,γ,hγ,dd⟩ := exists_actual_all_radius_differences ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  let B := max 1 (fourierConstant volumeExponent γ 0*E)
  let D := max 1 (fourierConstant volumeExponent γ 1*E)
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have dp : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,bp,D,dp,?_⟩
  intro s sp sides p hp hp' H J jr n L Y r M G lp mass tail
  have rp : 0 < r := by change (0:ℝ) < ((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have gp : 0 < G := mul_pos dp (Real.rpow_pos_of_pos rp _)
  have grad (j : ℕ) : |exactRadiusMass p (J:ℝ≥0∞) (j+1)-exactRadiusMass p (J:ℝ≥0∞) j| ≤ G := by
    have d1 := dd sp sides p hp hp' H J jr 1 j
    change |exactRadiusMass p (J:ℝ≥0∞) (j+1)-exactRadiusMass p (J:ℝ≥0∞) j| ≤ _ at d1
    norm_num only [Nat.cast_one,one_add_one_eq_two] at d1
    rw [mul_comm volumeExponent 2] at d1
    exact d1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg rp.le _))
  have room : exactRadiusMass p (J:ℝ≥0∞) n ≤ 2*G*M := by
    have d0 := dd sp sides p hp hp' H J jr 0 n
    change |exactRadiusMass p (J:ℝ≥0∞) n| ≤ _ at d0
    simp only [Nat.cast_zero,add_zero,mul_one] at d0
    have lin : exactRadiusMass p (J:ℝ≥0∞) n ≤ B*r^(-(armExponent+volumeExponent)) :=
      ((le_abs_self _).trans d0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg rp.le _))
    have mult : r^(-(armExponent+volumeExponent)) = r^(-(armExponent+2*volumeExponent))*r^volumeExponent := by
      rw [← Real.rpow_add rp]; congr 1; ring
    have lb : 1 ≤ D := le_max_left _ _
    have rr : 0 < r^(-(armExponent+2*volumeExponent)) := Real.rpow_pos_of_pos rp _
    have bb : 0 < B*r^volumeExponent := mul_pos bp (Real.rpow_pos_of_pos rp _)
    have hM : B*r^volumeExponent ≤ (M:ℝ) := Nat.le_ceil _
    rw [mult,mul_left_comm] at lin
    have sc : r^(-(armExponent+2*volumeExponent)) ≤ 2*G := by
      dsimp only [G]; nlinarith only [rr,mul_le_mul_of_nonneg_right lb rr.le]
    exact lin.trans (mul_le_mul sc hM bb.le (by positivity))
  exact conditional_radius_of_capped p J n M gp lp mass (fun j _ => grad (n+j)) room tail

#print axioms conditional_radius_under_actual_fisher
end KiwiLean.R404.Triangular
