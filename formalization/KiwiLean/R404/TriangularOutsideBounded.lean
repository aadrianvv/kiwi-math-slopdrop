import KiwiLean.R404.TriangularOutsideDyadic

/-! R404 §6: bounded characteristic scale is controlled by the
actual clipped finite-volume tails, with no Fourier input in this
part of the argument. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

theorem boundedReference_outside_cardinalityDecay
    {K C c T₀ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hT₀ : 1 ≤ T₀)
    (ordinary : ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 → FiniteRadiusAt p (referenceRadius p) K C c)
    (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 →
      referenceRadius p ≤ T₀ → ∀ n : ℕ, 2 ≤ n → 1 ≤ |cardinalityParameter n p| →
      |scaledCardinalityDiff j n p| ≤ B * (1+|cardinalityParameter n p|)^(-H) := by
  let η := 1+sizeExponent+(j:ℝ)
  let k := ⌈η+parameterExponent*H⌉₊+1
  let m := 2*k
  let A := C * ((2*m).factorial:ℝ)/c^(2*m) +
    ((volumeArmConstant K*(2:ℝ)^armExponent)^(m+1)*(m:ℝ)^(m+1)*72^m)
  let B₀ := (2:ℝ)^j*A*T₀^(volumeExponent*(k:ℝ))
  have hK' : 0 ≤ volumeArmConstant K := zero_le_one.trans (volumeArmConstant_ge_one K)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hk : η+parameterExponent*H ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ (⌈η+parameterExponent*H⌉₊)))
  have hm : 0 < m := by dsimp [m,k]; omega
  have hmk : (m:ℝ)/2 = (k:ℝ) := by dsimp [m]; push_cast; ring
  refine ⟨B₀*2^H,by positivity,?_⟩
  intro p hp hTn n hn hOut
  let T := referenceRadius p
  have hT : 1 ≤ T := referenceRadius_ge_one p hp
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans hn)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hσ : 0 ≤ parameterExponent := by norm_num [parameterExponent_eq]
  have hTv : T^volumeExponent ≤ (n:ℝ) := reference_pow_le_of_outside p hp n hOut
  have rad := ordinary p hp
  have tail' := finiteVolume_tail_le_clipped_power p hT hK hC hc hm hTv rad.arm rad.outer
  rw [hmk] at tail'
  let D := A*T^(-armExponent)*(T^volumeExponent/(n:ℝ))^(k:ℝ)
  have tail : (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} ≤ D := tail'
  have all (l : ℕ) (hl : n ≤ l) : |fullVolumeMass p l| ≤ D :=
    (abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ fullVolumeMass p l)).trans_le
      ((fullVolumeMass_le_finiteVolumeTail p hl).trans tail)
  have hd := diff_abs_le_of_pointBound (fullVolumeMass p) j n D all n le_rfl
  have hScale : T^(-armExponent)*T^(volumeExponent*(k:ℝ)) ≤ T₀^(volumeExponent*(k:ℝ)) := by
    have H₁ : T^(-armExponent) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hT (by norm_num [armExponent])
    have H₂ : T^(volumeExponent*(k:ℝ)) ≤ T₀^(volumeExponent*(k:ℝ)) :=
      Real.rpow_le_rpow hTp.le hTn (by norm_num [volumeExponent])
    exact (mul_le_mul_of_nonneg_right H₁ (by positivity)).trans (by simpa only [one_mul] using H₂)
  have he : (n:ℝ)^(η-(k:ℝ)) ≤ (n:ℝ)^(-(parameterExponent*H)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hk])
  have base : |scaledCardinalityDiff j n p| ≤ B₀*(n:ℝ)^(-(parameterExponent*H)) := by
    rw [scaledCardinalityDiff,abs_mul,abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
    calc
      _ ≤ (n:ℝ)^η * ((2:ℝ)^j*D) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = ((2:ℝ)^j*A)*(T^(-armExponent)*T^(volumeExponent*(k:ℝ)))*(n:ℝ)^(η-(k:ℝ)) := by
        dsimp only [D]
        rw [Real.div_rpow (Real.rpow_nonneg hTp.le _) hn0.le,← Real.rpow_mul hTp.le,Real.rpow_sub hn0]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hScale (by positivity)) he (by positivity) hB
  have hx : |cardinalityParameter n p| ≤ (n:ℝ)^parameterExponent := by
    rw [cardinalityParameter,abs_mul,abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
    calc
      _ ≤ 1*(n:ℝ)^parameterExponent :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [p.property.1],by linarith [p.property.2]⟩) (by positivity)
      _ = _ := one_mul _
  have hx' : 1+|cardinalityParameter n p| ≤ 2*(n:ℝ)^parameterExponent := by
    linarith only [hx,Real.one_le_rpow hn1 hσ]
  have hPow : (n:ℝ)^(-(parameterExponent*H)) ≤ (2:ℝ)^H * (1+|cardinalityParameter n p|)^(-H) := by
    calc
      _ = (2:ℝ)^H * (2*(n:ℝ)^parameterExponent)^(-H) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_mul hn0.le,← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
          add_neg_cancel,Real.rpow_zero,one_mul, mul_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx' (neg_nonpos.mpr hH)) (by positivity)
  exact (base.trans (mul_le_mul_of_nonneg_left hPow hB)).trans_eq (by ring)

/-- Literal outside-window form of (13), uniformly in p, derived
from ordinary rectangles and the reference Fourier shell inputs. -/
theorem outside_cardinalityDecay_of_reference_inputs
    (fourier : ReferenceFourierInputs) (rectangles : ReferenceRectangleInputs)
    (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ (n : ℕ), 2 ≤ n → ∀ p : Set.Icc (0:ℝ) 1,
      1 ≤ |cardinalityParameter n p| →
      |scaledCardinalityDiff j n p| ≤ B * (1+|cardinalityParameter n p|)^(-H) := by
  obtain ⟨K,C,c,hK,hC,hc,ordinary⟩ := reference_tails_of_rectangle rectangles
  obtain ⟨T₀,hT,A,hA,near⟩ := nearReference_outside_cardinalityDecay fourier hK hC hc ordinary j hH
  obtain ⟨B,hB,far⟩ := boundedReference_outside_cardinalityDecay hK hC hc hT ordinary j hH
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro n hn p hout
  have hp : (p:ℝ) ≠ 1/2 := by
    intro he
    norm_num [cardinalityParameter,he] at hout
  by_cases h : T₀ ≤ referenceRadius p
  · exact (near p hp h n hn hout).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (far p hp (le_of_not_ge h) n hn hout).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms boundedReference_outside_cardinalityDecay
#print axioms outside_cardinalityDecay_of_reference_inputs

end KiwiLean.R404.Triangular

