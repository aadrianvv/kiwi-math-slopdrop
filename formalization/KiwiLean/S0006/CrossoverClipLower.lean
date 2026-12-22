import KiwiLean.S0006.CrossoverClipVolume

/-! Matching lower volume estimate for the original near-critical waist.
The proof is valid uniformly down to arbitrarily small positive 2α−1. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff
set_option linter.unusedSectionVars false

noncomputable def crossLowShell (F : Type*) [NormedAddCommGroup F] (p : ℝ) : Set F :=
    closedBall 0 (1+p^2/8) \ closedBall 0 (1+p^2/16)
noncomputable def crossLowSlab (F : Type*) [NormedAddCommGroup F] (p : ℝ) : Set (ℝ × F) :=
    Icc (Real.sqrt p) ((11/10:ℝ)*Real.sqrt p) ×ˢ crossLowShell F p

lemma crossRad_lower_simple (α z : ℝ) (ha : 0≤α) :
    1+(2*α-1)*z^2-α^2*z^4 ≤ crossRadiusSq α z := by
  let s := Real.sqrt (1+4*α*z^2)
  have hs : 1≤s := by dsimp [s]; simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤1+4*α*z^2 by nlinarith [mul_nonneg ha (sq_nonneg z)])
  have hden : 4≤(1+s)^2 := by nlinarith [pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) (show 2≤1+s by linarith) 2]
  have h : 4*α^2*z^4/(1+s)^2≤α^2*z^4 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hden (show 0≤α^2*z^4 by positivity)])
  change _ ≤ 1+(2*α-1)*z^2-4*α^2*z^4/(1+s)^2
  linarith

lemma crossRad_upper_simple (α z : ℝ) : crossRadiusSq α z≤1+(2*α-1)*z^2 := by
  exact sub_le_self _ (by positivity)

private lemma cross_low_peak {F : Type*} [NormedAddCommGroup F] (α : ℝ)
    (ha : 1/2<α) (ha1 : α≤3/5) (z : ℝ) (y : F)
    (hz : 2*α-1≤z^2) (hz' : z^2≤(5/4:ℝ)*(2*α-1))
    (hy : ‖y‖≤1+(2*α-1)^2/8) : (z,y)∈crossOriginalProduct F α := by
  let p:=2*α-1
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p≤1 := by dsimp [p]; linarith
  have hp2 : p^2≤1 := by simpa using pow_le_pow_left₀ hp.le hp1 2
  have hα : 0≤α := by linarith
  have ha2 : α^2≤9/25 := by
    have hh := pow_le_pow_left₀ hα ha1 2
    norm_num at hh
    exact hh
  have hz4 : z^4≤(25/16:ℝ)*p^2 := by
    change z^2≤(5/4:ℝ)*p at hz'
    have hh := pow_le_pow_left₀ (sq_nonneg z) hz' 2
    nlinarith
  have hterm : α^2*z^4≤(9/16:ℝ)*p^2 := by
    have h := mul_le_mul ha2 hz4 (by positivity : 0≤z^4) (by norm_num : 0≤(9/25:ℝ))
    nlinarith
  have hpeak : 1+(7/16:ℝ)*p^2≤crossRadiusSq α z := by
    have hh := crossRad_lower_simple α z hα
    change 1+p*z^2-α^2*z^4≤_ at hh
    change p≤z^2 at hz
    nlinarith [mul_le_mul_of_nonneg_left hz hp.le]
  have hy2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  change ‖y‖^2≤(1+p^2/8)^2 at hy2
  change ‖y‖^2≤crossRadiusSq α z
  nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg p)]

private lemma cross_low_waist {F : Type*} [NormedAddCommGroup F] (α : ℝ)
    (ha : 1/2<α) (z : ℝ) (y : F)
    (hz : z^2≤(2*α-1)/400) (hy : 1+(2*α-1)^2/16<‖y‖) :
    (z,y)∉crossOriginalProduct F α := by
  let p := 2*α-1
  have hp : 0<p := by dsimp [p]; linarith
  have hupper := crossRad_upper_simple α z
  change crossRadiusSq α z≤1+p*z^2 at hupper
  change z^2≤p/400 at hz
  have hy2 := pow_lt_pow_left₀ hy (show 0≤1+p^2/16 by positivity) (by decide : (2:ℕ)≠0)
  change (1+p^2/16)^2<‖y‖^2 at hy2
  change ¬‖y‖^2≤crossRadiusSq α z
  nlinarith [mul_le_mul_of_nonneg_left hz hp.le,sq_nonneg (p^2)]

private lemma cross_low_slab_facts {F : Type*} [NormedAddCommGroup F] (α : ℝ)
    (ha : 1/2<α) (ha1 : α≤3/5) {z : ℝ} {y : F}
    (hp : (z,y)∈crossLowSlab F (2*α-1)) :
    (z,y)∈crossOriginalProduct F α ∧ (-z,y)∈crossOriginalProduct F α ∧
      (z-(21/20:ℝ)*Real.sqrt (2*α-1),y)∉crossOriginalProduct F α := by
  obtain ⟨⟨hzl,hzu⟩,hru',hrl'⟩ := hp
  let p:=2*α-1
  let h:=Real.sqrt p
  have hp0 : 0<p := by dsimp [p]; linarith
  have hh : 0<h := Real.sqrt_pos.mpr hp0
  have hh2 : h^2=p := Real.sq_sqrt hp0.le
  have hz : p≤z^2 := by rw [←hh2]; exact pow_le_pow_left₀ hh.le hzl 2
  have hz' : z^2≤(5/4:ℝ)*p := by
    have h2 := pow_le_pow_left₀ (hh.le.trans hzl) hzu 2
    change z^2≤((11/10:ℝ)*h)^2 at h2
    nlinarith
  have hy : 1+p^2/16<‖y‖ := by simpa [mem_closedBall,dist_zero_right,not_le] using hrl'
  have hy' : ‖y‖≤1+p^2/8 := by simpa [mem_closedBall,dist_zero_right] using hru'
  have hsmall : (z-(21/20:ℝ)*h)^2≤p/400 := by
    change h≤z at hzl
    change z≤(11/10:ℝ)*h at hzu
    have h₁ : -h/20≤z-(21/20:ℝ)*h := by linarith
    have h₂ : z-(21/20:ℝ)*h≤h/20 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  exact ⟨cross_low_peak α ha ha1 z y hz hz' hy',
    cross_low_peak α ha ha1 (-z) y (by rwa [neg_sq]) (by rwa [neg_sq]) hy',
    cross_low_waist α ha _ y hsmall hy⟩

private lemma cross_low_vertical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ) (hp : 0<p) {D : Set (ℝ × F)} (hD : Convex ℝ D)
    {z : ℝ} {y : F} (hz : Real.sqrt p≤z) (hpos : (z,y)∈D) (hneg : (-z,y)∈D) :
    (z-(21/20:ℝ)*Real.sqrt p,y)∈D := by
  let h:=Real.sqrt p
  have h0 : 0<h := Real.sqrt_pos.mpr hp
  have hz0 : 0<z := h0.trans_le hz
  let b := ((21/20:ℝ)*h)/(2*z)
  have hb : 0≤b := by dsimp [b]; positivity
  have hbu : b≤1 := (div_le_iff₀ (by positivity : 0<2*z)).mpr (by linarith)
  have hh := hD hpos hneg (sub_nonneg.mpr hbu) hb (by ring : 1-b+b=1)
  have heq : (1-b) • (z,y)+b • (-z,y)=(z-(21/20:ℝ)*h,y) := by
    ext
    · change (1-b)*z+b*(-z)=z-(21/20:ℝ)*h
      dsimp [b]; field_simp [hz0.ne']; ring
    · change (1-b) • y+b • y=y
      rw [← add_smul,sub_add_cancel,one_smul]
  rwa [heq] at hh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

theorem cross_low_slab_cover (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5)
    {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    volume (crossLowSlab F (2*α-1))≤volume (crossOriginalProduct F α ∆ D)+
      volume (crossOriginalProduct F α ∆ D)+volume (crossOriginalProduct F α ∆ D) := by
  let p:=2*α-1
  let M := crossOriginalProduct F α ∆ D
  let r := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl F)
  let t := (MeasurableEquiv.addRight (-((21/20:ℝ)*Real.sqrt p))).prodCongr (MeasurableEquiv.refl F)
  have hr : MeasurePreserving r volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))
  have ht : MeasurePreserving t volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (-((21/20:ℝ)*Real.sqrt p))).prod (MeasurePreserving.id (volume : Measure F))
  have hcover : crossLowSlab F p ⊆ (M ∪ r ⁻¹' M) ∪ t ⁻¹' M := by
    rintro ⟨z,y⟩ hp
    obtain ⟨ha',hb,hc⟩ := cross_low_slab_facts α ha ha1 hp
    by_cases h₁ : (z,y)∈D
    · by_cases h₂ : (-z,y)∈D
      · exact Or.inr (show (z-(21/20:ℝ)*Real.sqrt p,y)∈M from
          Or.inr ⟨cross_low_vertical p (by dsimp [p]; linarith) hD hp.1.1 h₁ h₂,hc⟩)
      · exact Or.inl (Or.inr (show (-z,y)∈M from Or.inl ⟨hb,h₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨ha',h₁⟩))
  calc
    _ ≤ volume ((M ∪ r ⁻¹' M) ∪ t ⁻¹' M) := measure_mono hcover
    _ ≤ volume (M ∪ r ⁻¹' M)+volume (t ⁻¹' M) := measure_union_le _ _
    _ ≤ (volume M+volume (r ⁻¹' M))+volume (t ⁻¹' M) := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [hr.measure_preimage_emb r.measurableEmbedding,ht.measure_preimage_emb t.measurableEmbedding]

private lemma cross_power_gap_linear (m : ℕ) {b a : ℝ} (hb : 1≤b) (ha : b≤a) : (m:ℝ)*(a-b)≤a^m-b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ : (0:ℝ)≤m := by positivity
    have h₁ := one_le_pow₀ (hb.trans ha) (n:=m)
    have h₂ := mul_le_mul_of_nonneg_left ih (show b≥0 by linarith)
    have h₃ := mul_le_mul_of_nonneg_right hb (mul_nonneg h₀ (sub_nonneg.mpr ha))
    have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith

theorem cross_low_slab_volume (p : ℝ) (hp : 0<p) :
    (Real.sqrt p/10)*((Module.finrank ℝ F:ℝ)*p^2/16)*(volume : Measure F).real (closedBall 0 1) ≤
      (volume : Measure (ℝ × F)).real (crossLowSlab F p) := by
  let a:=1+p^2/8
  let b:=1+p^2/16
  have hb : 1≤b := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
  have hba : b≤a := by dsimp [a,b]; nlinarith [sq_nonneg p]
  have hh := cross_power_gap_linear (Module.finrank ℝ F) hb hba
  have hgap : a-b=p^2/16 := by dsimp [a,b]; ring
  rw [hgap] at hh
  have hs := Real.sqrt_nonneg p
  change _≤((volume : Measure ℝ).prod (volume : Measure F)).real _
  rw [crossLowSlab,measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith)]
  change _ ≤ ((11/10:ℝ)*Real.sqrt p-Real.sqrt p)*volume.real (closedBall (0:F) a \ closedBall 0 b)
  rw [measureReal_sdiff (closedBall_subset_closedBall hba) isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    addHaar_real_closedBall' _ _ (zero_le_one.trans hb),addHaar_real_closedBall' _ _ (zero_le_one.trans (hb.trans hba))]
  have hV : 0≤(volume : Measure F).real (closedBall 0 1) := measureReal_nonneg
  have h := mul_le_mul_of_nonneg_right hh (mul_nonneg hs hV)
  nlinarith

theorem cross_distance_lower_numerator (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5)
    {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    ENNReal.ofReal ((Module.finrank ℝ F:ℝ)*(2*α-1)^2*Real.sqrt (2*α-1)/480*
      (volume : Measure F).real (closedBall 0 1)) ≤ volume (crossOriginalProduct F α ∆ D) := by
  let M:=crossOriginalProduct F α ∆ D
  by_cases hf : volume M=⊤
  · simp [M,hf]
  have hc := cross_low_slab_cover α ha ha1 hD
  have hreal := ENNReal.toReal_mono (show volume M+volume M+volume M≠⊤ by finiteness) hc
  change _≤(volume M+volume M+volume M).toReal at hreal
  rw [ENNReal.toReal_add (by finiteness) hf,ENNReal.toReal_add hf hf] at hreal
  have h := cross_low_slab_volume (F:=F) (2*α-1) (by linarith)
  change ENNReal.ofReal _≤volume M
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  simp only [measureReal_def] at h ⊢
  linarith

end KiwiLean.S0006
