import KiwiLean.R404.TriangularReservoirGainGeometry

/-! R404: the one-sided mass gain from ordinary core-arm moments.
A checked second-moment argument and the geometric shield transfer
replace an assumed one-sided probability on the wired mass. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

/-- Elementary second-moment estimate with explicit constants. The
first moment need only be bounded below by the supplied c. -/
theorem measureReal_half_first_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hI : Integrable Y μ) (hL : MemLp Y (ENNReal.ofReal 2) μ)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hfirst : c ≤ ∫ ω, Y ω ∂μ) (hsecond : (∫ ω, Y ω ^ 2 ∂μ) ≤ B) :
    c^2/(4*B) ≤ μ.real {ω | c/2 ≤ Y ω} := by
  let T := {ω | c/2 ≤ Y ω}
  have hT : MeasurableSet T := measurableSet_le measurable_const hY
  let g := T.indicator (fun _ => (1 : ℝ))
  have hg (ω) : 0 ≤ g ω ∧ g ω ≤ 1 := by
    by_cases h : ω ∈ T <;> simp [g,h]
  have hgL : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound ((measurable_const.indicator hT).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hg ω).1]; exact (hg ω).2)
  have he (ω) : T.indicator Y ω = Y ω * g ω := by
    by_cases h : ω ∈ T <;> simp [g,h]
  have hI' : Integrable (fun ω => Y ω * g ω) μ := by
    simp_rw [← he]
    exact hI.indicator hT
  have hp : (∫ ω, Y ω ∂μ) ≤ (∫ ω, Y ω * g ω ∂μ) + c/2 := by
    have hC : (∫ _ω : Ω, c/2 ∂μ) = c/2 := by simp
    rw [← hC, ← integral_add hI' (integrable_const _)]
    refine integral_mono hI (hI'.add (integrable_const _)) ?_
    intro ω
    by_cases h : ω ∈ T
    · simp [g,h]
      positivity
    · have hlt : Y ω < c/2 := lt_of_not_ge h
      simpa [g,h] using hlt.le
  have hpos : (c/2) ≤ (∫ ω, Y ω * g ω ∂μ) := by linarith
  have hh : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 2)).mpr (by norm_num)
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (ae_of_all _ hY₀) (ae_of_all _ fun ω => (hg ω).1) hL hgL
  have hgpow : (fun ω => g ω ^ (2 : ℝ)) = g := by
    funext ω
    by_cases h : ω ∈ T <;> simp [g,h]
  have hgint : (∫ ω, g ω ∂μ) = μ.real T := integral_indicator_one hT
  rw [hgpow, hgint] at hm
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hm
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ c/2) (hpos.trans hm) 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt measureReal_nonneg] at hsq
  have hb : (c/2)^2 ≤ B * μ.real T :=
    hsq.trans (mul_le_mul_of_nonneg_right hsecond measureReal_nonneg)
  change c^2/(4*B) ≤ μ.real T
  apply (div_le_iff₀ (by positivity : 0 < 4*B)).mpr
  nlinarith

theorem fullPlaneArmCount_cast_eq_sum (A : Finset Site) (L : ℕ) (ω : Config) :
    (fullPlaneArmCount A L ω : ℝ) =
      ∑ x ∈ A, (fullPlaneArm x L).indicator (fun _ => (1 : ℝ)) ω := by
  rw [fullPlaneArmCount, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ω ∈ fullPlaneArm x L <;> simp [h]

theorem measurable_fullPlaneArmCount_real (A : Finset Site) (L : ℕ) :
    Measurable (fun ω : Config => (fullPlaneArmCount A L ω : ℝ)) := by
  simp_rw [fullPlaneArmCount_cast_eq_sum]
  exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (measurableSet_fullPlaneArm x L)

theorem integral_fullPlaneArmCount (p : Set.Icc (0 : ℝ) 1) (A : Finset Site) (L : ℕ) :
    (∫ ω, (fullPlaneArmCount A L ω : ℝ) ∂siteLaw p) =
      ∑ x ∈ A, (siteLaw p).real (fullPlaneArm x L) := by
  simp_rw [fullPlaneArmCount_cast_eq_sum]
  rw [integral_finsetSum _ (fun x _ => (integrable_const _).indicator (measurableSet_fullPlaneArm x L))]
  exact Finset.sum_congr rfl (fun x _ => integral_indicator_one (measurableSet_fullPlaneArm x L))

theorem integral_fullPlaneArmCount_sq (p : Set.Icc (0 : ℝ) 1) (A : Finset Site) (L : ℕ) :
    (∫ ω, (fullPlaneArmCount A L ω : ℝ)^2 ∂siteLaw p) =
      ∑ x ∈ A, ∑ y ∈ A, (siteLaw p).real (fullPlaneArm x L ∩ fullPlaneArm y L) := by
  have he (ω : Config) : (fullPlaneArmCount A L ω : ℝ)^2 =
      ∑ x ∈ A, ∑ y ∈ A, (fullPlaneArm x L ∩ fullPlaneArm y L).indicator (fun _ => (1 : ℝ)) ω := by
    rw [fullPlaneArmCount_cast_eq_sum, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : ω ∈ fullPlaneArm x L <;> by_cases hy : ω ∈ fullPlaneArm y L <;> simp [hx,hy]
  have hI (x y : Site) : Integrable
      ((fullPlaneArm x L ∩ fullPlaneArm y L).indicator (fun _ => (1 : ℝ))) (siteLaw p) :=
    (integrable_const _).indicator ((measurableSet_fullPlaneArm x L).inter (measurableSet_fullPlaneArm y L))
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hI x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hI x y)]
  exact Finset.sum_congr rfl (fun y _ =>
    integral_indicator_one ((measurableSet_fullPlaneArm x L).inter (measurableSet_fullPlaneArm y L)))

theorem fullPlaneArmCount_lower_of_moments (p : Set.Icc (0 : ℝ) 1) (A : Finset Site) (L : ℕ)
    {m s M : ℝ} (hm : 0 < m) (hs : 0 < s) (hM : 0 < M)
    (hfirst : m*M ≤ (∫ ω, (fullPlaneArmCount A L ω : ℝ) ∂siteLaw p))
    (hsecond : (∫ ω, (fullPlaneArmCount A L ω : ℝ)^2 ∂siteLaw p) ≤ s*M^2) :
    m^2/(4*s) ≤ (siteLaw p).real {ω | (m/2)*M ≤ (fullPlaneArmCount A L ω : ℝ)} := by
  let Y (ω : Config) : ℝ := fullPlaneArmCount A L ω
  have hY : Measurable Y := measurable_fullPlaneArmCount_real A L
  have hY₀ (ω) : 0 ≤ Y ω := by unfold Y; positivity
  have hb : ∀ᵐ ω ∂siteLaw p, ‖Y ω‖ ≤ (A.card : ℝ) := ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hY₀ ω)]
    unfold Y fullPlaneArmCount
    exact_mod_cast A.card_filter_le (fun x => ω ∈ fullPlaneArm x L)
  have hi : Integrable Y (siteLaw p) :=
    (integrable_const _).mono' hY.aestronglyMeasurable hb
  have hl : MemLp Y (ENNReal.ofReal 2) (siteLaw p) := MemLp.of_bound hY.aestronglyMeasurable _ hb
  have h := measureReal_half_first_moment hY hY₀ hi hl
    (mul_pos hm hM) (mul_pos hs (sq_pos_of_pos hM)) hfirst hsecond
  have he : (m*M)^2/(4*(s*M^2)) = m^2/(4*s) := by field_simp
  have hmid : (m*M)/2 = (m/2)*M := by ring
  simpa only [he,hmid] using h

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Actual one-sided mass gain on the central resampling coupling.
Only the ordinary first and second arm-count moments, monotone
coupling, and a closed shielding certificate are supplied. -/
theorem wiredLoss_prob_ge_moment_lower {i : ι} (hfin : (G.interior i).Finite)
    (A : Finset Site) (L : ℕ)
    (hA : ∀ x ∈ A, x ∈ G.interior i ∧ ∀ y ∈ G.interior i, latticeDist x y < L)
    (p : Set.Icc (0 : ℝ) 1) (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)))
    [IsProbabilityMeasure γ] (hγ : Measure.map Prod.fst γ = G.interiorLaw i p)
    (hmon : ∀ᵐ w ∂γ, ∀ a, w.2 a = true → w.1 a = true)
    (hshield : ∀ᵐ w ∂γ, G.ClosedShield i w.2 A)
    {m s M : ℝ} (hm : 0 < m) (hs : 0 < s) (hM : 0 < M)
    (hfirst : m*M ≤ (∫ ω, (fullPlaneArmCount A L ω : ℝ) ∂siteLaw p))
    (hsecond : (∫ ω, (fullPlaneArmCount A L ω : ℝ)^2 ∂siteLaw p) ≤ s*M^2) :
    m^2/(4*s) ≤ γ.real {w | (m/2)*M ≤ (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ)} :=
  (fullPlaneArmCount_lower_of_moments p A L hm hs hM hfirst hsecond).trans
    (G.wiredLoss_prob_ge_openArmCount hfin A L hA p γ hγ hmon hshield _)

#print axioms measureReal_half_first_moment
#print axioms integral_fullPlaneArmCount_sq
#print axioms wiredLoss_prob_ge_moment_lower

end ReservoirGeometry
end KiwiLean.R404.Triangular
