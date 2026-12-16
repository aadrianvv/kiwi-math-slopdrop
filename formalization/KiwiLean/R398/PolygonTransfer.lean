import KiwiLean.R398.PolygonRadii
import KiwiLean.R398.QuantitativeDiameter
import KiwiLean.R398.DiskNormalize

/-! The polygon tests used by the diameter transfer follow from the
uniform conformal-radius one-arm prefactor. The two digital domains
change each threshold by at most two lattice units. Rescaling the
radius comparison by 2J times the polygon radius gives the required
uniform J^(5/48+η') loss, with η'=min η 1. -/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped Topology ENNReal
noncomputable section

def polygonCoefficient (c : ℝ) (n : ℕ) (t : Dir n → ℝ) : ℝ :=
  c * (polygonCrad n t)^(-oneArmExponent)

private theorem normalize_polygon_radius {r J q R K c η p : ℝ}
    (hJ : 0 < J) (hr : 8*J ≤ r) (hq : 1/J ≤ q)
    (hR : (r-4*J)*q ≤ R ∧ R ≤ (r+4*J)*q)
    (hK : 0 < K) (hc : 0 < c) (hη : 0 < η)
    (h : |R^oneArmExponent*p-c| ≤ K*R^(-η)) :
    |r^oneArmExponent*p-c*q^(-oneArmExponent)| ≤
      ((2*K*(1/2:ℝ)^(-η)+4*c)*(2:ℝ)^(min η 1))*J^(oneArmExponent+min η 1)*r^(-(min η 1)) := by
  let a := oneArmExponent
  let e := min η 1
  let D := 2*J*q
  let s := r/(2*J)
  let S := R/D
  let K' := 2*K*(1/2:ℝ)^(-η)+4*c
  have ha := oneArmExponent_pos
  have he : 0 < e := lt_min hη zero_lt_one
  have hr' : 0 < r := by linarith
  have hq' : 0 < q := (by positivity : 0 < 1/J).trans_le hq
  have hD : 0 < D := by unfold D; positivity
  have hD' : 1 ≤ D := by
    have hh := (div_le_iff₀ hJ).1 hq
    unfold D
    linarith
  have hs : 4 ≤ s := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hRp : 0 < R := (mul_pos (by linarith) hq').trans_le hR.1
  have hS : 0 < S := div_pos hRp hD
  have hid₁ : s*D = r*q := by unfold s D; field_simp
  have hid₂ : S*D = R := by unfold S; field_simp
  have hh : |s-S| ≤ 2 := by
    have hh' : s-S = (r*q-R)/D := by unfold s S D; field_simp
    rw [hh',abs_div,abs_of_pos hD,div_le_iff₀ hD]
    have hdiff : |r*q-R| ≤ 4*J*q := by
      exact abs_le.mpr ⟨by linarith [hR.2],by linarith [hR.1]⟩
    exact hdiff.trans_eq (by unfold D; ring)
  have hmain : |S^oneArmExponent*(D^oneArmExponent*p)-c| ≤ K*S^(-η) := by
    rw [← mul_assoc,← Real.mul_rpow hS.le hD.le,hid₂]
    apply h.trans
    have hSR : S ≤ R := by rw [← hid₂]; exact le_mul_of_one_le_right hS.le hD'
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hS hSR (by linarith)) hK.le
  have hsR := Arm.shift_scale hs hh hK hc hη hmain
  change |s^a*(D^a*p)-c| ≤ K'*s^(-e) at hsR
  have halt : |(r*q)^a*p-c| ≤ K'*s^(-e) := by
    rw [← mul_assoc,← Real.mul_rpow (by linarith : 0 ≤ s) hD.le,hid₁] at hsR
    exact hsR
  have hre : r^a*p-c*q^(-a) = q^(-a)*((r*q)^a*p-c) := by
    rw [Real.mul_rpow hr'.le hq'.le,Real.rpow_neg hq'.le]
    have hb := (Real.rpow_pos_of_pos hq' a).ne'
    field_simp
  have hqa : q^(-a) ≤ J^a := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1/J) hq (by linarith)).trans_eq ?_
    rw [Real.div_rpow zero_le_one hJ.le,one_rpow,Real.rpow_neg hJ.le,div_inv_eq_mul,one_mul]
  have hsr : s^(-e) = r^(-e)*(2:ℝ)^e*J^e := by
    unfold s
    rw [Real.div_rpow hr'.le (by positivity),Real.rpow_neg (by positivity : 0 ≤ 2*J),
      div_inv_eq_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hJ.le,mul_assoc]
  have hK' : 0 < K' := by unfold K'; positivity
  change |r^a*p-c*q^(-a)| ≤ (K'*(2:ℝ)^e)*J^(a+e)*r^(-e)
  rw [hre,abs_mul,abs_of_nonneg (Real.rpow_nonneg hq'.le _)]
  calc
    _ ≤ q^(-a)*(K'*s^(-e)) := mul_le_mul_of_nonneg_left halt (by positivity)
    _ ≤ J^a*(K'*s^(-e)) := mul_le_mul_of_nonneg_right hqa (by positivity)
    _ = _ := by rw [hsr,Real.rpow_add hJ]; ring

/-- All polygon-test coefficients are built from the same absolute site
prefactor, and from the conformal radii of the exact open polygons. -/
theorem polygonAsymptotic_of_uniformPrefactor {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (h : Arm.UniformPrefactor c η) :
    ∃ A : PolygonAsymptotic criticalLaw,
      A.coefficient = polygonCoefficient c ∧ A.eta = min η 1 := by
  obtain ⟨K,R₀,hK,hu⟩ := h
  let E := (2*K*(1/2:ℝ)^(-η)+4*c)*(2:ℝ)^(min η 1)
  let H := max 8 (R₀+4)
  have hE : 0 ≤ E := by unfold E; positivity
  have hH : 1 ≤ H := (by norm_num : (1:ℝ) ≤ 8).trans (le_max_left _ _)
  have square : 0 < polygonCoefficient c 2 (fun _ => 1) := by
    unfold polygonCoefficient
    have hb := (polygonCrad_bounds (n := 2) (J := 1) (by norm_num) (by norm_num)
      (t := fun _ => 1) (by simp)).1
    have hp : 0 < polygonCrad 2 (fun _ => 1) := by norm_num at hb; linarith
    positivity
  refine ⟨⟨polygonCoefficient c,min η 1,lt_min hη zero_lt_one,E,hE,H,hH,square,?_⟩,rfl,rfl⟩
  intro n J hn hJ r hr t ht
  have hJ' : (0:ℝ) < J := by positivity
  have hr₈ : 8*(J:ℝ) ≤ r := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hJ'.le).trans hr
  have hr' : 0 < r := by linarith
  have hq := (polygonCrad_bounds hn hJ ht).1
  have near (b : ℝ) (hb : b ∈ Icc (0:ℝ) 2) :
      |r^oneArmExponent*Arm.armProb (polygonDomain n (fun i => r*t i+b)) -
        polygonCoefficient c n t| ≤ E*(J:ℝ)^(oneArmExponent+min η 1)*r^(-(min η 1)) := by
    let V := polygonDomain n (fun i => r*t i+b)
    have hTV (i : Dir n) : 0 ≤ t i := (by positivity : 0 ≤ 1/(J:ℝ)).trans (ht i).1
    have hpos (i : Dir n) : 0 ≤ r*t i+b := add_nonneg (mul_nonneg hr'.le (hTV i)) hb.1
    have hup (i : Dir n) : r*t i+b ≤ r+2 := by
      linarith [mul_le_mul_of_nonneg_left (ht i).2 hr'.le,hb.2]
    have hdom := polygonDomain_domain hn hup hpos
    have hR := scaled_polygonRadius_bounds hn hJ hr₈ hb ht
    have hlarge : R₀ ≤ Arm.radius V := by
      refine le_trans ?_ hR.1
      have hh := mul_le_mul_of_nonneg_left (le_max_right 8 (R₀+4)) hJ'.le
      have hR' : R₀ ≤ (r-4*(J:ℝ))/(J:ℝ) := (le_div_iff₀ hJ').2 (by linarith)
      rw [div_eq_mul_inv,← one_div] at hR'
      exact hR'.trans (mul_le_mul_of_nonneg_left hq (by linarith))
    exact normalize_polygon_radius hJ' hr₈ hq hR hK hc hη (hu V hdom hlarge)
  have hl := abs_le.mp (near 2 (right_mem_Icc.mpr (by norm_num)))
  have hh := abs_le.mp (near 0 (left_mem_Icc.mpr (by norm_num)))
  simp only [add_zero] at hh
  have htpos (i : Dir n) : 0 ≤ r*t i := mul_nonneg hr'.le ((by positivity : 0 ≤ 1/(J:ℝ)).trans (ht i).1)
  have lower : Arm.armProb (polygonDomain n (fun i => r*t i+2)) ≤
      criticalLaw.real (polygonHit n (fun i => r*t i)) :=
    measureReal_mono (boundaryArm_enlarged_subset_polygonHit n _)
  have upper : criticalLaw.real (polygonHit n (fun i => r*t i)) ≤
      Arm.armProb (polygonDomain n (fun i => r*t i)) :=
    measureReal_mono (polygonHit_subset_boundaryArm htpos)
  have hpow := Real.rpow_nonneg hr'.le oneArmExponent
  exact abs_le.mpr ⟨by linarith [hl.1,mul_le_mul_of_nonneg_left lower hpow],
    by linarith [hh.2,mul_le_mul_of_nonneg_left upper hpow]⟩

/-- The entire diameter prefactor follows from the uniform one-arm
prefactor on lattice domains, with no remaining geometric or polygon
approximation hypothesis. -/
theorem diameter_of_uniformPrefactor {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (h : Arm.UniformPrefactor c η) :
    ∃ cdiam : ℝ, 0 < cdiam ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient c n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨A,hA,_⟩ := polygonAsymptotic_of_uniformPrefactor hc hη h
  obtain ⟨cd,hcd,hlim,C,hC,hbd⟩ := critical_diameter_prefactor A
  exact ⟨cd,hcd,by unfold PolygonAsymptotic.gridCoeff at hlim; rwa [hA] at hlim,C,hC,hbd⟩

theorem diameter_of_ratioPower {η : ℝ} (hη : 0 < η) (h : Arm.RatioPower η) :
    ∃ c cdiam : ℝ, 0 < c ∧ 0 < cdiam ∧ Arm.UniformPrefactor c η ∧
      Arm.DiskPrefactor c (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient c n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨c,hc,hu,hdisk,_⟩ := Arm.absolute_of_ratio hη h
  obtain ⟨cd,hcd,hlim,C,hC,hbd⟩ := diameter_of_uniformPrefactor hc hη hu
  exact ⟨c,cd,hc,hcd,hu,hdisk,hlim,C,hC,hbd⟩

end
end KiwiLean.R398
