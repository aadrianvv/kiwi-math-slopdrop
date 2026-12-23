import KiwiLean.S0006.SaturatedWaist
import KiwiLean.S0006.SaturatedBallVolume
import KiwiLean.S0006.Dec23TuplePowers

/-! Dimension-uniform positive relative distance of the bounded analytic
latitude perturbation. -/
namespace KiwiLean.S0006
open scoped ENNReal symmDiff InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
set_option linter.unusedSectionVars false

lemma satOuter_pow_bound {α : ℝ} (ha : 0≤α) (ha1 : α≤1) {n : ℕ} (hn : 0<n) :
    (1-α/((2*n:ℕ):ℝ))⁻¹^n≤2 := by
  have hm : 0<2*n := by omega
  have hε : α/((2*n:ℕ):ℝ)<1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hm)]
    simp only [one_mul]
    exact ha1.trans_lt (by exact_mod_cast (show 1<2*n by omega))
  exact Proportional.thin_outer_pow ha ha1 hm le_rfl hε

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma satWaist_coord (α : ℝ) (n : ℕ) :
    (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' satBody α (2*n) (axis F) = satWaistProduct F α n := by
  ext p
  have hnorm : ‖toLp 2 p‖ = Real.sqrt (p.1^2+‖p.2‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (toLp 2 p))]
    congr 1
    have hh := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 p)
    change ‖toLp 2 p‖^2 = ‖p.1‖^2+‖p.2‖^2 at hh
    simpa [Real.norm_eq_abs,sq_abs] using hh
  change satGauge α (2*n) (axial (axis F)) (toLp 2 p) ≤ 1 ↔ _
  rw [satGauge,hnorm,axial_coord]
  rfl

theorem satBody_mass_bound {α : ℝ} (ha : 0≤α) (ha1 : α≤1) {n : ℕ} (hn : 2≤n)
    (hd : Module.finrank ℝ F = n-1) :
    (volume : Measure (WithLp 2 (ℝ × F))).real (satBody α (2*n) (axis F)) ≤
      (8/Real.sqrt (n:ℝ))*(volume : Measure F).real (closedBall 0 1) := by
  let R := (1-α/((2*n:ℕ):ℝ))⁻¹
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have heq : ((2*n:ℕ):ℝ)=2*n := by push_cast; ring
  have hε : α/((2*n:ℕ):ℝ)<1 := by
    rw [heq,div_lt_iff₀ (by positivity),one_mul]
    have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
    linarith
  have hR : 0<R := inv_pos.mpr (sub_pos.mpr hε)
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × F))=n := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × F)).finrank_eq,Module.finrank_prod,Module.finrank_self,hd]
    omega
  have hb := measureReal_mono (μ := (volume : Measure (WithLp 2 (ℝ × F)))) (satBody_subset_outer α ha (2*n) hε (axis F) axis_unit)
    (isCompact_closedBall _ _).measure_lt_top.ne
  change _ ≤ (volume : Measure (WithLp 2 (ℝ × F))).real (closedBall 0 R) at hb
  rw [addHaar_real_closedBall' _ _ hR.le,hdim] at hb
  have hpow := satOuter_pow_bound ha ha1 (show 0<n by omega)
  have hV : 0 ≤ (volume : Measure (WithLp 2 (ℝ × F))).real (closedBall 0 1) := measureReal_nonneg
  have H := unitBall_split_volume_bound (F:=F) (by rw [hd]; omega)
  rw [hd] at H
  have hd0 : 0<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hd' : (n:ℝ)/2 ≤ ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have h : 2≤(n:ℝ) := by exact_mod_cast hn
    linarith
  have hsqrt : Real.sqrt (2*Real.pi/((n-1:ℕ):ℝ)) ≤ 4/Real.sqrt (n:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt hn0.le]
    apply (div_le_div_iff₀ hd0 hn0).mpr
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hn0.le]
  have hV' : 0 ≤ (volume : Measure F).real (closedBall 0 1) := measureReal_nonneg
  have hstep := mul_le_mul_of_nonneg_right hsqrt hV'
  have h := mul_le_mul_of_nonneg_right hpow hV
  calc
    _ ≤ _ := hb
    _ ≤ 2*(volume : Measure (WithLp 2 (ℝ × F))).real (closedBall 0 1) := h
    _ ≤ 2*(4/Real.sqrt (n:ℝ)*(volume : Measure F).real (closedBall 0 1)) := mul_le_mul_of_nonneg_left (H.trans hstep) (by norm_num)
    _ = _ := by ring

theorem sat_ambient_distance {η : ℝ} (hη : 0<η) (hη' : η≤1/200) {n : ℕ} (hn : 2≤n)
    (hd : Module.finrank ℝ F=n-1) {D : Set (WithLp 2 (ℝ × F))} (hD : Convex ℝ D) :
    ENNReal.ofReal ((η^3*Real.sqrt η/192)*volume.real (satBody (1/2+100*η) (2*n) (axis F))) ≤
      volume (satBody (1/2+100*η) (2*n) (axis F) ∆ D) := by
  let T := satBody (1/2+100*η) (2*n) (axis F)
  by_cases hf : volume (T ∆ D)=⊤
  · change _ ≤ volume (T ∆ D)
    rw [hf]
    exact le_top
  have hC := satWaist_coord (F:=F) (1/2+100*η) n
  let D' := (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' D
  have hD' : Convex ℝ D' := hD.linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ × F)).symm.toLinearMap
  have hvol := (WithLp.volume_preserving_toLp ℝ F).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × F)).measurableEmbedding (T ∆ D)
  rw [preimage_symmDiff] at hvol
  change volume (((toLp 2) ⁻¹' satBody (1/2+100*η) (2*n) (axis F)) ∆ D') = _ at hvol
  rw [hC] at hvol
  have hcover := sat_slab_cover hη hη' (show 0<n by omega) hD'
  rw [hvol] at hcover
  have hreal := ENNReal.toReal_mono (show volume (T ∆ D)+volume (T ∆ D)+volume (T ∆ D)≠⊤ by finiteness) hcover
  rw [ENNReal.toReal_add (by finiteness) hf,ENNReal.toReal_add hf hf] at hreal
  have hslab := sat_slab_volume (F:=F) hη hn hd
  have hmass := satBody_mass_bound (F:=F) (α:=1/2+100*η) (by positivity) (by linarith) hn hd
  have hc : 0≤η^3*Real.sqrt η/192 := by positivity
  have hheight : satWaistHeight η n = Real.sqrt η/Real.sqrt (n:ℝ) := by rw [satWaistHeight,Real.sqrt_div hη.le]
  have hh := mul_le_mul_of_nonneg_left hmass hc
  rw [hheight] at hslab
  change ENNReal.ofReal ((η^3*Real.sqrt η/192)*volume.real T) ≤ volume (T ∆ D)
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  have he : (η^3*Real.sqrt η/192)*(8/Real.sqrt (n:ℝ)*(volume : Measure F).real (closedBall 0 1))=
      (1/3:ℝ)*((η^3/8)*(Real.sqrt η/Real.sqrt (n:ℝ))*(volume : Measure F).real (closedBall 0 1)) := by ring
  rw [he] at hh
  simp only [measureReal_def] at hslab hh ⊢
  linarith

end KiwiLean.S0006
