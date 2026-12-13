import KiwiLean.P5e.TubeVertical
import KiwiLean.P5e.AnchoredGain
import KiwiLean.P5e.AnchorBlocks
import KiwiLean.P5e.ConeTail
import KiwiLean.P5e.HorizonStop
import KiwiLean.P5e.DisplacementCap
import KiwiLean.P5e.SurvivalAdapter

namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart Tube Bonus
open scoped NNReal ENNReal
noncomputable section

/-- Brownian paths have a nontrivial probability of
installing an extra anchored chain at each triadic scale. -/
theorem standard_planar_inputs :
    ∃ (C ε : ℝ), 0 < ε ∧ (∀ᵐ x ∂planarLaw, entrance x ≠ ∞) ∧
      (∀ u : ℝ, 1 ≤ u →
        planarLaw.real {x | u < (entrance x).toReal} ≤ C / u^(1/3:ℝ)) ∧
      (∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
        1/4 ≤ (∫ x, min (score x 0 (clock entrance x k):ℝ) H ∂planarLaw) / H) := by
  let B := wiener unitCov
  let P := Law B
  have H := wiener_spec unitCov
  obtain ⟨Ct,_,hTail⟩ := Wedge.survival_bound H standard_endpoint
  obtain ⟨hf,hs⟩ := survival_adapter hTail
  obtain ⟨C,hC,hcap⟩ := displacement_cap H entrance_stop hf hs
  obtain ⟨a,ha,c,hc,hArrival⟩ := Wedge.compact_entrance H standard_endpoint
  let D := max a (1000*C)
  let e := min (a/2) (1/2)
  let L := 4*D
  have hD : 1000*C ≤ D := le_max_right _ _
  have haD : a ≤ D := le_max_left _ _
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e ≤ 1/2 := min_le_right _ _
  have hea : e < a := (min_le_left _ _).trans_lt (by linarith)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨cv,hcv,hvertical⟩ :=
    vertical_probability a D e L he he' hea haD (by linarith) hL
  obtain ⟨ci,hci,hembed⟩ :=
    embedded_probability a D e C L he he' hea haD hC hD le_rfl hf
  let I : Bonus.Pieces P (parts entrance) :=
    ⟨parts_meas entrance_stop,parts_iid H entrance_stop hf,parts_law H entrance_stop hf⟩
  have hg := entrance_steps I (starts B) hf
  have hex (k : ℕ) (hk : 0 < k) :
      ∃ (R : ℝ) (r : ℝ≥0), R = (k:ℝ)^(3/2:ℝ) ∧ 1 ≤ R ∧
        Real.sqrt (r:ℝ) = R ∧ 0 < r ∧ c/(k:ℝ) ≤ P.real (arrival a R) := by
    let R := (k:ℝ)^(3/2:ℝ)
    let r : ℝ≥0 := R.toNNReal ^ 2
    have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
    have hR' : 0 < R := by linarith
    have hr : Real.sqrt (r:ℝ) = R := by
      change Real.sqrt ((R.toNNReal : ℝ)^2) = R
      rw [Real.coe_toNNReal _ hR'.le,Real.sqrt_sq hR'.le]
    have hr' : 0 < r := by dsimp [r]; exact pow_pos (Real.toNNReal_pos.mpr hR') _
    have hpow : R^Wedge.p = (k:ℝ) := by
      dsimp [R,Wedge.p]
      rw [← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    refine ⟨R,r,rfl,hR,hr,hr',?_⟩
    rw [← hpow]
    exact hArrival R hR
  have hu (k : ℕ) (hk : 0 < k) :
      (cv*c)/(k:ℝ) ≤ P.real (parts entrance 0 ⁻¹' vertical (L * (k:ℝ)^(3/2:ℝ))) := by
    obtain ⟨R,r,hkR,hR,hr,hp,harr⟩ := hex k hk
    rw [← hkR, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left harr hcv.le).trans (hvertical R r hR hr hp)
  have hv (k : ℕ) (M : ℝ) (hk : 0 < k) (hM : 0 < M)
      (hnorm : 1/4 ≤ normalized P (parts entrance) (anchoredPay k) M) :
      (ci*c*(1/16:ℝ)^32)/(k:ℝ) ≤
        P.real (parts entrance 0 ⁻¹' Embedded M (L * (k:ℝ)^(3/2:ℝ))) := by
    obtain ⟨R,r,hkR,hR,hr,hp,harr⟩ := hex k hk
    rw [← hkR]
    have hCa : 0 ≤ C*R := mul_nonneg (by linarith) (by linarith)
    have hcap' := hcap k hk
    rw [← hkR] at hcap'
    have hi := insertion_lower I hg hM hCa hnorm hcap'
    calc
      ci*c*(1/16:ℝ)^32/(k:ℝ) = ci*(c/(k:ℝ))*(1/16:ℝ)^32 := by ring
      _ ≤ ci * P.real (arrival a R) * P.real (Insertion entrance k M (C*R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left harr hci.le) hi
          (by positivity) (mul_nonneg hci.le measureReal_nonneg)
      _ ≤ _ := hembed R r k M hR hr hp hM
  obtain ⟨ε,hε,hgain⟩ := anchored_gain I hg (mul_pos hcv hc)
    (mul_pos (mul_pos hci hc) (by positivity : 0 < (1/16:ℝ)^32)) hu hv
  exact ⟨Ct,ε,hε,hf,hs,hgain⟩

theorem standard_planar_gamma_gt_third :
    (1:ℝ)/3 < gamma (wiener unitCov) := by
  obtain ⟨_,ε,hε,hf,hs,hgain⟩ := standard_planar_inputs
  exact (show (1:ℝ)/3 < (1+ε)/3 by linarith).trans_le
    (stop_gamma hε entrance_stop hf hs hgain)

#print axioms standard_planar_gamma_gt_third
end
end KiwiLean.P5e
