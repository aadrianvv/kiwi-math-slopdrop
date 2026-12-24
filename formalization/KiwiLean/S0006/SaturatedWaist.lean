import KiwiLean.S0006.SaturatedBody
import KiwiLean.S0006.FixedDistance

/-! A microscopic but persistent waist: the relative perturbation of the
unit ball is O(1/n), yet a shell of radial thickness ~1/n and latitude
width ~1/√n is present near each peak and absent near the equator. -/
namespace KiwiLean.S0006
open scoped ENNReal symmDiff InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
set_option linter.unusedSectionVars false

lemma satLatitude_upper (α : ℝ) (ha : 0≤α) (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t^2≤1) :
    satLatitude α m t ≤ α*t^2 := by
  have hc : 0<(m:ℝ) := by exact_mod_cast hm
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤ -(t^2) by linarith) m
  rw [← sub_eq_add_neg] at hb
  have h : (1-(1-t^2)^m)/(m:ℝ)≤t^2 := (div_le_iff₀ hc).mpr (by nlinarith)
  rw [satLatitude]
  convert mul_le_mul_of_nonneg_left h ha using 1 ; ring

private lemma pow_bern_lower (m : ℕ) {q : ℝ} (_hq : 0≤q) (hq1 : q≤1) :
    1-(m:ℝ)*q ≤ (1-q)^m := by
  have hh := one_add_mul_le_pow (show (-2:ℝ)≤ -q by linarith) m
  simpa only [← sub_eq_add_neg,mul_neg] using hh

private lemma pow_quadratic_upper (m : ℕ) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    (1-q)^m ≤ 1-(m:ℝ)*q+(m:ℝ)^2*q^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_right (pow_bern_lower m hq hq1) hq
    have hc : (0:ℝ)≤m := by positivity
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg hc (sq_nonneg q)]

lemma satLatitude_lower (α : ℝ) (ha : 0≤α) (m : ℕ) (hm : 0<m) (t : ℝ) (ht : t^2≤1) :
    α*t^2*(1-(m:ℝ)*t^2) ≤ satLatitude α m t := by
  have hc : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh := pow_quadratic_upper m (sq_nonneg t) ht
  have h : t^2*(1-(m:ℝ)*t^2) ≤ (1-(1-t^2)^m)/(m:ℝ) :=
    (le_div_iff₀ hc).mpr (by nlinarith)
  rw [satLatitude]
  convert mul_le_mul_of_nonneg_left h ha using 1 <;> ring

noncomputable def satWaistProduct (F : Type*) [NormedAddCommGroup F] (α : ℝ) (n : ℕ) : Set (ℝ × F) :=
    {p | let r := Real.sqrt (p.1^2+‖p.2‖^2); r*(1-satLatitude α (2*n) (p.1/r))≤1}

noncomputable def satWaistShell (F : Type*) [NormedAddCommGroup F] (η : ℝ) (n : ℕ) : Set F :=
    closedBall 0 (1+η^2/(2*(n:ℝ))) \ closedBall 0 (1+η^2/(4*(n:ℝ)))

noncomputable def satWaistHeight (η : ℝ) (n : ℕ) : ℝ := Real.sqrt (η/(n:ℝ))

noncomputable def satWaistSlab (F : Type*) [NormedAddCommGroup F] (η : ℝ) (n : ℕ) : Set (ℝ × F) :=
    Icc (satWaistHeight η n) ((1+η)*satWaistHeight η n) ×ˢ satWaistShell F η n

/-- Peak slices contain the shell. The latitude parameter α is written
1/2+100η to leave simple quantitative margins in elementary estimates. -/
private lemma sat_peak_mem {F : Type*} [NormedAddCommGroup F] {η : ℝ} (hη : 0<η) (hη' : η≤1/200)
    {n : ℕ} (hn : 0<n) {z : ℝ} {y : F}
    (hz : z^2≥η/(n:ℝ)) (hz' : z^2≤4*η/(n:ℝ))
    (hy : 1≤‖y‖) (hy' : ‖y‖≤1+η^2/(2*(n:ℝ))) :
    (z,y) ∈ satWaistProduct F (1/2+100*η) n := by
  let α : ℝ := 1/2+100*η
  let r := Real.sqrt (z^2+‖y‖^2)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hα : 0≤α := by dsimp [α]; positivity
  have hα1 : α≤1 := by dsimp [α]; linarith
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=z^2+‖y‖^2 := Real.sq_sqrt (by positivity)
  have hry : ‖y‖≤r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr0).mp
    nlinarith [sq_nonneg z]
  have hr1 : 1≤r := hy.trans hry
  have hr : 0<r := by linarith
  have hz0 : 0≤z^2 := sq_nonneg _
  have hr_sub : r-‖y‖≤z^2/2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hry) (show 0≤r+‖y‖-2 by linarith)
    nlinarith
  have hrad : r≤1+3*η := by
    have hzn : z^2≤4*η := by
      apply hz'.trans (div_le_self (by positivity) hn1)
    have hyn : ‖y‖≤1+η^2/2 := by
      apply hy'.trans
      have hh := div_le_self (show 0≤η^2/2 by positivity) hn1
      rw [div_div] at hh
      linarith
    nlinarith [mul_nonneg hη.le (show 0≤1-η by linarith)]
  have ht : (z/r)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
    nlinarith [sq_nonneg ‖y‖]
  have ht' : (z/r)^2 ≤ z^2 := by rw [div_pow]; exact div_le_self hz0 (by simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hr1 2)
  have hnt : ((2*n:ℕ):ℝ)*(z/r)^2 ≤ 8*η := by
    have h := mul_le_mul_of_nonneg_left ht' hn0.le
    have h' := (le_div_iff₀ hn0).mp hz'
    push_cast
    nlinarith
  have hmargin : (1/2+η)*r ≤ α*(1-8*η) := by
    have hm := mul_le_mul_of_nonneg_left hrad (show 0≤1/2+η by positivity)
    dsimp [α]
    nlinarith [mul_nonneg hη.le (show 0≤1/200-η by linarith)]
  have hb := satLatitude_lower α hα (2*n) (by omega) (z/r) ht
  have hl : α*(z/r)^2*(1-8*η) ≤ satLatitude α (2*n) (z/r) := by
    exact (mul_le_mul_of_nonneg_left (show 1-8*η≤1-((2*n:ℕ):ℝ)*(z/r)^2 by linarith)
      (by positivity)).trans hb
  have hh := mul_le_mul_of_nonneg_left hl hr.le
  have hcoeff : (1/2+η)*z^2 ≤ r*(satLatitude α (2*n) (z/r)) := by
    have hh' : α*(1-8*η)*z^2/r ≤ r*satLatitude α (2*n) (z/r) := by
      convert hh using 1
      field_simp [hr.ne']
    have hm := mul_le_mul_of_nonneg_right hmargin hz0
    exact ((le_div_iff₀ hr).mpr (by nlinarith : ((1/2+η)*z^2)*r ≤ α*(1-8*η)*z^2)).trans hh'
  have hdeep : η^2/(n:ℝ) ≤ η*z^2 := by
    convert mul_le_mul_of_nonneg_left hz hη.le using 1
    ring
  change r*(1-satLatitude α (2*n) (z/r))≤1
  rw [show η^2/(2*(n:ℝ))=(η^2/(n:ℝ))/2 by ring] at hy'
  nlinarith [div_nonneg (sq_nonneg η) hn0.le]

private lemma sat_waist_nonmem {F : Type*} [NormedAddCommGroup F] {η : ℝ}
    (hη : 0<η) (hη' : η≤1/200) {n : ℕ} (hn : 0<n) {z : ℝ} {y : F}
    (hz : z^2 ≤ η^3/(4*(n:ℝ))) (hy : 1+η^2/(4*(n:ℝ)) < ‖y‖) :
    (z,y) ∉ satWaistProduct F (1/2+100*η) n := by
  let α : ℝ := 1/2+100*η
  let r := Real.sqrt (z^2+‖y‖^2)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hα : 0≤α := by dsimp [α]; positivity
  have hα1 : α≤1 := by dsimp [α]; linarith
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=z^2+‖y‖^2 := Real.sq_sqrt (by positivity)
  have hry : ‖y‖≤r := (sq_le_sq₀ (norm_nonneg _) hr0).mp (by nlinarith [sq_nonneg z])
  have hr1 : 1≤r := by nlinarith [div_nonneg (sq_nonneg η) (show 0≤4*(n:ℝ) by positivity)]
  have hr : 0<r := by linarith
  have ht : (z/r)^2≤1 := by rw [div_pow,div_le_iff₀ (sq_pos_of_pos hr),one_mul]; nlinarith [sq_nonneg ‖y‖]
  have hlat := satLatitude_upper α hα (2*n) (by omega) (z/r) ht
  have h : r*satLatitude α (2*n) (z/r) ≤ z^2 := by
    have hh := mul_le_mul_of_nonneg_left hlat hr.le
    have hh' : r*satLatitude α (2*n) (z/r) ≤ α*z^2/r := by
      convert hh using 1
      field_simp [hr.ne']
    exact hh'.trans ((div_le_self (by positivity) hr1).trans (by nlinarith [mul_le_mul_of_nonneg_right hα1 (sq_nonneg z)]))
  have hstrict : η^3/(4*(n:ℝ)) < η^2/(4*(n:ℝ)) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_pos (sq_pos_of_pos hη) (show 0<1-η by linarith)]
  change ¬r*(1-satLatitude α (2*n) (z/r))≤1
  nlinarith

private lemma sat_slab_facts {F : Type*} [NormedAddCommGroup F] {η : ℝ}
    (hη : 0<η) (hη' : η≤1/200) {n : ℕ} (hn : 0<n) {z : ℝ} {y : F}
    (hp : (z,y) ∈ satWaistSlab F η n) :
    (z,y) ∈ satWaistProduct F (1/2+100*η) n ∧ (-z,y) ∈ satWaistProduct F (1/2+100*η) n ∧
    (z-(1+η/2)*satWaistHeight η n,y) ∉ satWaistProduct F (1/2+100*η) n := by
  obtain ⟨⟨hzl,hzu⟩,hru',hrl'⟩ := hp
  let h := satWaistHeight η n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hh : 0<h := Real.sqrt_pos.mpr (by positivity)
  have hh2 : h^2=η/(n:ℝ) := Real.sq_sqrt (by positivity)
  have hy : 1+η^2/(4*(n:ℝ))<‖y‖ := by simpa [mem_closedBall,dist_zero_right,not_le] using hrl'
  have hy' : ‖y‖≤1+η^2/(2*(n:ℝ)) := by simpa [mem_closedBall,dist_zero_right] using hru'
  have hy1 : 1≤‖y‖ := by nlinarith [div_nonneg (sq_nonneg η) (show 0≤4*(n:ℝ) by positivity)]
  have hz : z^2≥η/(n:ℝ) := by rw [← hh2]; exact pow_le_pow_left₀ hh.le hzl 2
  have hz' : z^2≤4*η/(n:ℝ) := by
    have hz2 : z≤2*h := hzu.trans (by nlinarith [mul_nonneg hh.le (show 0≤1-η by linarith)])
    calc
      _ ≤ (2*h)^2 := pow_le_pow_left₀ (hh.le.trans hzl) hz2 2
      _ = _ := by rw [mul_pow,hh2]; ring
  have hsmall : (z-(1+η/2)*h)^2≤η^3/(4*(n:ℝ)) := by
    have hh₁ : -(η/2*h)≤z-(1+η/2)*h := by linarith
    have hh₂ : z-(1+η/2)*h≤η/2*h := by linarith
    have hs := mul_nonneg (sub_nonneg.mpr hh₁) (sub_nonneg.mpr hh₂)
    have heq : (η/2*h)^2=η^3/(4*(n:ℝ)) := by rw [mul_pow,hh2]; ring
    nlinarith
  refine ⟨sat_peak_mem hη hη' hn hz hz' hy1 hy',sat_peak_mem hη hη' hn (by rwa [neg_sq]) (by rwa [neg_sq]) hy1 hy',?_⟩
  exact sat_waist_nonmem hη hη' hn hsmall hy

private lemma sat_waist_of_endpoints {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : ℝ} (hη : 0<η) (hη' : η≤1/200) {n : ℕ} (hn : 0<n)
    {D : Set (ℝ × F)} (hD : Convex ℝ D) {z : ℝ} {y : F} (hz : satWaistHeight η n≤z)
    (hpos : (z,y)∈D) (hneg : (-z,y)∈D) :
    (z-(1+η/2)*satWaistHeight η n,y)∈D := by
  let h := satWaistHeight η n
  have h0 : 0<h := Real.sqrt_pos.mpr (by positivity)
  have hz0 : 0<z := h0.trans_le hz
  let b := ((1+η/2)*h)/(2*z)
  have hb : 0≤b := by dsimp [b]; positivity
  have hbu : b≤1 := (div_le_iff₀ (by positivity : 0<2*z)).mpr (by nlinarith [mul_nonneg h0.le (show 0≤1-η/2 by linarith)])
  have hD' := hD hpos hneg (sub_nonneg.mpr hbu) hb (show 1-b+b=1 by ring)
  have heq : (1-b) • (z,y)+b • (-z,y)=(z-(1+η/2)*h,y) := by
    ext
    · change (1-b)*z+b*(-z)=z-(1+η/2)*h
      dsimp [b]; field_simp [hz0.ne']; ring
    · change (1-b) • y+b • y=y
      rw [← add_smul,sub_add_cancel,one_smul]
  rwa [heq] at hD'

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

theorem sat_slab_cover {η : ℝ} (hη : 0<η) (hη' : η≤1/200) {n : ℕ} (hn : 0<n)
    {D : Set (ℝ × F)} (hD : Convex ℝ D) :
    volume (satWaistSlab F η n) ≤ volume (satWaistProduct F (1/2+100*η) n ∆ D)+
      volume (satWaistProduct F (1/2+100*η) n ∆ D)+volume (satWaistProduct F (1/2+100*η) n ∆ D) := by
  let M := satWaistProduct F (1/2+100*η) n ∆ D
  let r := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl F)
  let t := (MeasurableEquiv.addRight (-((1+η/2)*satWaistHeight η n))).prodCongr (MeasurableEquiv.refl F)
  have hr : MeasurePreserving r volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))
  have ht : MeasurePreserving t volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (-((1+η/2)*satWaistHeight η n))).prod (MeasurePreserving.id (volume : Measure F))
  have hcover : satWaistSlab F η n ⊆ (M ∪ r ⁻¹' M) ∪ t ⁻¹' M := by
    rintro ⟨z,y⟩ hp
    obtain ⟨ha,hb,hc⟩ := sat_slab_facts hη hη' hn hp
    by_cases h₁ : (z,y)∈D
    · by_cases h₂ : (-z,y)∈D
      · exact Or.inr (show (z-(1+η/2)*satWaistHeight η n,y)∈M from
          Or.inr ⟨sat_waist_of_endpoints hη hη' hn hD hp.1.1 h₁ h₂,hc⟩)
      · exact Or.inl (Or.inr (show (-z,y)∈M from Or.inl ⟨hb,h₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨ha,h₁⟩))
  calc
    _ ≤ volume ((M ∪ r ⁻¹' M) ∪ t ⁻¹' M) := measure_mono hcover
    _ ≤ volume (M ∪ r ⁻¹' M)+volume (t ⁻¹' M) := measure_union_le _ _
    _ ≤ (volume M+volume (r ⁻¹' M))+volume (t ⁻¹' M) := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [hr.measure_preimage_emb r.measurableEmbedding,ht.measure_preimage_emb t.measurableEmbedding]

private lemma powers_gap_linear (m : ℕ) {b a : ℝ} (hb : 1≤b) (ha : b≤a) : (m:ℝ)*(a-b)≤a^m-b^m := by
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

theorem sat_slab_volume {η : ℝ} (hη : 0<η) {n : ℕ} (hn : 2≤n)
    (hd : Module.finrank ℝ F = n-1) :
    (η^3/8)*satWaistHeight η n*(volume : Measure F).real (closedBall 0 1) ≤
      (volume : Measure (ℝ × F)).real (satWaistSlab F η n) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh : 0<satWaistHeight η n := by dsimp [satWaistHeight]; positivity
  let lo := 1+η^2/(4*(n:ℝ))
  let hi := 1+η^2/(2*(n:ℝ))
  have hlo : 1≤lo := by dsimp [lo]; exact le_add_of_nonneg_right (by positivity)
  have hhi : lo≤hi := by
    dsimp [lo,hi]
    have hh := div_le_div_of_nonneg_left (sq_nonneg η) (by positivity : 0<2*(n:ℝ)) (by linarith : 2*(n:ℝ)≤4*n)
    linarith
  have hpow := powers_gap_linear (n-1) hlo hhi
  have hgap : hi-lo=η^2/(4*(n:ℝ)) := by dsimp [lo,hi]; ring
  have hd' : (n:ℝ)/2 ≤ ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have h : 2≤(n:ℝ) := by exact_mod_cast hn
    linarith
  rw [hgap] at hpow
  have hpow' : η^2/8 ≤ hi^(n-1)-lo^(n-1) := by
    have h := mul_le_mul_of_nonneg_right hd' (show 0≤η^2/(4*(n:ℝ)) by positivity)
    have heq : (n:ℝ)/2*(η^2/(4*(n:ℝ)))=η^2/8 := by field_simp [hn0.ne']; ring
    linarith
  change _ ≤ ((volume : Measure ℝ).prod (volume : Measure F)).real _
  rw [satWaistSlab,measureReal_prod_prod,Real.volume_real_Icc_of_le (by nlinarith [mul_nonneg hh.le hη.le]),satWaistShell]
  change _ ≤ ((1+η)*satWaistHeight η n-satWaistHeight η n) * volume.real (closedBall (0:F) hi \ closedBall (0:F) lo)
  rw [measureReal_sdiff (closedBall_subset_closedBall hhi) isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    addHaar_real_closedBall' _ _ (zero_le_one.trans hlo),addHaar_real_closedBall' _ _ (zero_le_one.trans (hlo.trans hhi)),hd]
  have hv : 0≤(volume : Measure F).real (closedBall 0 1) := measureReal_nonneg
  have hh' := mul_le_mul_of_nonneg_right hpow' (mul_nonneg hη.le (mul_nonneg hh.le hv))
  nlinarith

end KiwiLean.S0006
