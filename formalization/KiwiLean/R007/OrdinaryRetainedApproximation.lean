import KiwiLean.R007.OrdinaryRetainedPrice
import KiwiLean.R007.OrdinaryMiddleLoss
import KiwiLean.R007.OrdinaryPermanentGrid

/-! On every fixed retained soft wall, delete all middle comparisons at
arbitrarily small relative cost. First choose the coupling tolerance,
then the two end widths, before taking the large side limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem ordinary_middle_parameters {r C B D ε : ℝ} (ar : 1 / sqrt 2 < r) (r1 : r < 1)
    (c0 : 0 ≤ C) (ep : 0 < ε) :
    ∃ (w : ℝ) (j K : ℕ), 0 < w ∧ 0 < j ∧ 0 < K ∧ exp (j:ℝ) ≤ K ∧
      let E := physicalBillAmplitude r (3*w)
      0 ≤ E ∧ (D+E+1)*r^j ≤ 1/2 ∧ C/w^48 + B*(D+E+1)*r^j/(1-r) ≤ ε := by
  let w := 1 + C/(ε/2)
  have wp : 0 < w := by unfold w; positivity
  have large : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have fee : C / w^48 ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity : 0 < w^48)).mpr
    rw [mul_comm]
    apply (div_le_iff₀ (half_pos ep)).mp
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one w).symm.le.trans (pow_le_pow_right₀ large (by decide : 1 ≤ 48)))
  have rp : 0 < r := (by positivity : 0 < (1:ℝ)/sqrt 2).trans ar
  have den : 0 < 1 - (1/sqrt 2)/r := sub_pos.mpr ((div_lt_one rp).mpr ar)
  let E := physicalBillAmplitude r (3*w)
  have e0 : 0 ≤ E := by unfold E physicalBillAmplitude; positivity
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1
  have u : Tendsto (fun j : ℕ => (D+E+1)*r^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using decay.const_mul (D+E+1)
  have v : Tendsto (fun j : ℕ => B*(D+E+1)*r^j/(1-r)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (decay.const_mul (B*(D+E+1))).div_const (1-r)
  obtain ⟨j,jp,hu,hv⟩ := ((eventually_gt_atTop 0).and
    ((u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (v.eventually (gt_mem_nhds (half_pos ep))))).exists
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (j:ℝ))
  exact ⟨w,j,K,wp,jp,Nat.cast_pos.mp ((exp_pos _).trans hK),hK.le,e0,hu.le,
    (add_le_add fee hv.le).trans_eq (add_halves ε)⟩

theorem slope_marked_middle {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r D ε : ℝ} (ar : 1 / sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    (dp : 0 ≤ D) {R : ℝ} (rn : 0 ≤ R) (ep : 0 < ε) :
    ∃ (K : ℕ) (a : ℝ), 0 < K ∧ 0 < a ∧ a < 1 ∧
    ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m:ℝ) ≤ M),
      ∀ b : ℕ → ℝ, (∀ k ≤ m, b k ≤ k + R*k*sqrt M) →
      ∀ B : Set (ArrayPair m),
      let T := log ((m:ℝ)+1)
      let A := ordinarySoftWall J T D (-log r)
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (F ⁻¹' (ordinaryEarlyComparison m m b ∩ B)) -
        Q.real (F ⁻¹' (ordinaryCompactComparison K a m b ∩ B))| ≤ ε * softMass P J T D (-log r) := by
  obtain ⟨C,c0,S⟩ := permanent_physical_grid J law (g:=1/sqrt 2) le_rfl ar r1.le br 48 le_rfl
  obtain ⟨B,_,H⟩ := ordinary_integer_tube_price law
  obtain ⟨w,j,K,wp,jp,kp,width,e0,small,fee⟩ := ordinary_middle_parameters (B:=B) (D:=D+R) ar r1 c0 ep
  rw [show D + R + physicalBillAmplitude r (3*w) = D + (physicalBillAmplitude r (3*w) + R) by ring] at small fee
  let a := exp (-(j:ℝ))
  have ap : 0 < a := exp_pos _
  have au : a < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast jp))
  let η := -log r
  let E := physicalBillAmplitude r (3*w)
  have rp : 0 < r := (by positivity : 0 < (1:ℝ)/sqrt 2).trans ar
  have hp : 0 < η := neg_pos.mpr (log_neg rp r1)
  have rate : exp (-η) = r := by rw [show -η = log r by exact neg_neg _,exp_log rp]
  refine ⟨K,a,kp,ap,au,?_⟩
  filter_upwards [eventually_ge_atTop K,(ordinary_side_log_tendsto tendsto_id).eventually_ge_atTop 1]
    with m km time
  intro hm M mp lim b bound marks
  let T := log ((m:ℝ)+1)
  let A := ordinarySoftWall J T D η
  let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
  let F := fun z => (permanentGibbsPair J hm mp lim z).swap
  let X := fun y (z : PermanentSample Ω m) => J (interior T (log y)) z.1.1.1
  let proj := fun z : PermanentSample Ω m => z.1.1.1
  let Z := softMass P J T D η
  have grid : Q.real (integerCouplingBad m η E (actualUnscaledSign M F) X) ≤ Z*C/w^48 :=
    S hm mp lim (grid T) (fun q => softProfile T D η (grid T q)) time
      (grid_mem (zero_le_one.trans time)) (fun _ => mul_nonneg dp (exp_pos _).le) wp
  have project : MeasurePreserving proj Q (P.restrict A) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  have tube : Q.real (proj ⁻¹' ordinaryIntegerTube J T D η (D+(E+R)+1) j) ≤ B*(D+(E+R)+1)*r^j/(1-r)*Z := by
    rw [project.measureReal_preimage (ordinary_integer_tube_meas J T D η (D+(E+R)+1) j).nullMeasurableSet]
    have big : 0 < D+(E+R)+1 := by unfold E; positivity
    have H' := H (T:=T) time dp hp big (j:=j) (by rwa [rate])
    rw [rate] at H'
    exact H'
  let U := F ⁻¹' ordinaryEarlyComparison m m b
  let V := F ⁻¹' ordinaryCompactComparison K a m b
  have sub : U ⊆ V := Set.preimage_mono (ordinary_all_subset_compact km ap b)
  have z0 : 0 ≤ Z := measureReal_nonneg
  have loss : Q.real (V \ U) ≤ ε * Z := by
    have incl := slope_middle_loss_subset J width mp lim dp e0 hp.le
      (physical_rate_small ar.le r1.le).2 F b rn bound
    apply (measureReal_mono incl (measure_ne_top Q _)).trans
    apply (measureReal_union_le ..).trans
    apply (add_le_add grid tube).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right fee z0)
    dsimp only [E]
    exact le_of_eq (by ring)
  let U' := U ∩ (F ⁻¹' marks)
  let V' := V ∩ (F ⁻¹' marks)
  have incl : U' ⊆ V' := fun _ hz => ⟨sub hz.1,hz.2⟩
  have loss' : Q.real (V' \ U') ≤ ε * Z := by
    refine (measureReal_mono ?_).trans loss
    exact fun z hz => ⟨hz.1.1,fun hu => hz.2 ⟨hu,hz.1.2⟩⟩
  change |Q.real U' - Q.real V'| ≤ ε * Z
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono incl))]
  apply sub_le_iff_le_add.mpr
  have cover : V' ⊆ (V' \ U') ∪ U' := by
    intro z hz
    by_cases h : z ∈ U'
    · exact Or.inr h
    · exact Or.inl ⟨hz,h⟩
  exact (measureReal_mono cover).trans ((measureReal_union_le ..).trans (add_le_add loss' le_rfl))

#print axioms slope_marked_middle

theorem slope_retained_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r D ε : ℝ} (ar : 1 / sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    (dp : 0 ≤ D) {R : ℝ} (rn : 0 ≤ R) (ep : 0 < ε) :
    ∃ (K : ℕ) (a : ℝ), 0 < K ∧ 0 < a ∧ a < 1 ∧
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, (m:ℝ) ≤ M →
      ∀ b : ℕ → ℝ, (∀ k ≤ m, b k ≤ k + R*k*sqrt M) →
      |ordinaryRetainedPrice J D (-log r) m M b -
        ordinaryCompactPrice J K a D (-log r) m M b| ≤ ε := by
  obtain ⟨K,a,kp,ap,au,S⟩ := slope_marked_middle law ar r1 br dp rn ep
  refine ⟨K,a,kp,ap,au,?_⟩
  filter_upwards [S,eventually_gt_atTop 0] with m estimate hm
  intro M lim b bound
  have mp : 0 < M := lt_of_lt_of_le (by exact_mod_cast hm) lim
  let Z := softMass P J (log ((m:ℝ)+1)) D (-log r)
  have z0 : 0 ≤ Z := measureReal_nonneg
  have gap := estimate hm mp lim b bound Set.univ
  simp only [inter_univ] at gap
  rw [ordinaryRetainedPrice,ordinaryCompactPrice,ordinaryRetainedMass,ordinaryCompactMass,
    dite_eq_left ⟨hm,mp,lim⟩,dite_eq_left ⟨hm,mp,lim⟩,← sub_div,abs_div]
  change |_ - _| / |Z| ≤ ε
  rw [abs_of_nonneg z0]
  rcases z0.eq_or_lt with z|z
  · rw [← z,div_zero]
    exact ep.le
  · exact (div_le_iff₀ z).mpr gap

theorem ordinary_retained_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r D ε : ℝ} (ar : 1 / sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    (dp : 0 ≤ D) (ep : 0 < ε) :
    ∃ (K : ℕ) (a : ℝ), 0 < K ∧ 0 < a ∧ a < 1 ∧
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, (m:ℝ) ≤ M →
      ∀ b : ℕ → ℝ, (∀ k ≤ m, |b k| ≤ k) →
      |ordinaryRetainedPrice J D (-log r) m M b -
        ordinaryCompactPrice J K a D (-log r) m M b| ≤ ε := by
  obtain ⟨K,a,kp,ap,au,S⟩ := slope_retained_approximation law ar r1 br dp (le_refl 0) ep
  refine ⟨K,a,kp,ap,au,?_⟩
  filter_upwards [S] with m approx
  intro M lim b bound
  apply approx M lim b
  intro k hk
  simpa using (le_abs_self (b k)).trans (bound k hk)

#print axioms slope_retained_approximation
#print axioms ordinary_middle_parameters
#print axioms ordinary_retained_approximation
end KiwiLean.R007.Gaussian
