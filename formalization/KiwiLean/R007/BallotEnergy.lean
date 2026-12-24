import KiwiLean.R007.BallotMass
import KiwiLean.R007.EarlyWingCoupling
import KiwiLean.R007.UniformWingMoments

/-! # The ballot energy bound for a geometric pair, uniform over the mesh -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped ENNReal NNReal Classical Topology

theorem single_energy {M : ℝ} (hM : 0 < M) {a i : ℕ} (ha : a ≤ i+1) :
    let G := geometricMeasure (geomSuccess (boltzTilt M hM) i)
    Integrable (fun n : ℕ => ((a:ℝ) * n)^2) G ∧
      (∫ n : ℕ, ((a:ℝ) * n)^2 ∂G) ≤ 2*M^2 := by
  intro G
  have hi : Integrable (fun n : ℕ => ((a:ℝ) * n)^2) G := by
    simp_rw [mul_pow]
    exact (geom_integrable_pow _ (geomSuccess_ne_zero _ _) 2).const_mul _
  refine ⟨hi,?_⟩
  let h := ((i:ℝ)+1)/M
  have hp : 0 < h := by unfold h; positivity
  have he : G = unitExp.map (rounded h) := by
    rw [rounded_unitExp_law h hp]
    exact congrArg geometricMeasure (boltzmann_success_as_exp M hM _)
  rw [he] at hi ⊢
  have ht : Integrable (fun x : ℝ => x^2) unitExp :=
    Integrable.of_integral_ne_zero (by rw [unitExp_pow_moment]; norm_num)
  rw [integral_map (measurable_rounded h).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hl := (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_rounded h).aemeasurable).mp hi
  apply le_trans _ (le_of_eq (show (∫ x, M^2*x^2 ∂unitExp) = 2*M^2 by
    rw [integral_const_mul,unitExp_pow_moment]; norm_num [Nat.factorial]; ring))
  apply integral_mono_ae hl (ht.const_mul _)
  filter_upwards [unitExp_nonnegative] with x hx
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc : h * rounded h x ≤ x := sub_nonneg.mp (roundingLoss_bounds hp hx).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hM.le)
  rw [←mul_assoc,show M*h = (i:ℝ)+1 by unfold h; field_simp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)

variable {d : ℕ}
theorem pair_energy {M : ℝ} (hM : 0 < M) (a : Fin d → ℕ) (i : Fin d)
    (ha : a i ≤ i.val+1) :
    let μ := pairLaw (boltzTilt M hM) d
    Integrable (fun v => (balStep a v i:ℝ)^2) μ ∧
      (∫ v, (balStep a v i:ℝ)^2 ∂μ) ≤ 4*M^2 := by
  intro μ
  let G (j : Fin d) := geometricMeasure (geomSuccess (boltzTilt M hM) j.val)
  let F (n : ℕ) := ((a i:ℝ)*n)^2
  have h1 : MeasurePreserving (fun v : ArrayPair d => v.1 i) μ (G i) :=
    (measurePreserving_eval G i).comp measurePreserving_fst
  have h2 : MeasurePreserving (fun v : ArrayPair d => v.2 i) μ (G i) :=
    (measurePreserving_eval G i).comp measurePreserving_snd
  obtain ⟨hi,hu⟩ := single_energy hM ha
  have hi1 : Integrable (fun v => F (v.1 i)) μ := h1.integrable_comp_of_integrable hi
  have hi2 : Integrable (fun v => F (v.2 i)) μ := h2.integrable_comp_of_integrable hi
  have hm : AEStronglyMeasurable F (G i) := (measurable_of_countable F).aestronglyMeasurable
  have hle (v : ArrayPair d) : (balStep a v i:ℝ)^2 ≤ F (v.1 i) + F (v.2 i) := by
    unfold F balStep
    push_cast
    nlinarith only [show 0 ≤ (a i:ℝ)^2 * v.1 i * v.2 i by positivity]
  have hI : Integrable (fun v => (balStep a v i:ℝ)^2) μ := by
    apply (hi1.add hi2).mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle v
  refine ⟨hI,(integral_mono hI (hi1.add hi2) hle).trans ?_⟩
  change (∫ v, F (v.1 i) + F (v.2 i) ∂μ) ≤ _
  rw [integral_add hi1 hi2]
  apply le_trans (add_le_add (h1.hasLaw.integral_comp hm).le (h2.hasLaw.integral_comp hm).le)
  exact (add_le_add hu hu).trans_eq (by ring)

theorem weighted_ballot {M x : ℝ} (hM : 0 < M) (a : Fin d → ℕ) (ha : ∀ i, a i ≤ i.val+1)
    (L : ℕ) (hl : 0 < L) (hs : (univ.filter fun i => a i ≠ 0).card ≤ L)
    (hx : 2 ≤ x) (hb : x ≤ M*√(L:ℝ)) :
    x/(160*(M*√(L:ℝ))) ≤ (pairLaw (boltzTilt M hM) d).real (ballot a x) := by
  let μ := pairLaw (boltzTilt M hM) d
  have hi (i : Fin d) : Integrable (fun v => (balStep a v i:ℝ)^2) μ :=
    (pair_energy hM a i (ha i)).1
  have hI : Integrable (fun v => energy (balStep a v)) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ v, energy (balStep a v) ∂μ) ≤ L*(4*M^2) := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => hi i)]
    rw [←sum_filter_of_ne (p:=fun i => a i ≠ 0) (by
      intro i _ h
      by_contra! h'
      simp [balStep,h'] at h)]
    apply (sum_le_sum (fun i _ => (pair_energy hM a i (ha i)).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have hE : 24*(∫ v, energy (balStep a v) ∂μ) ≤ μ.real Set.univ * (10*(M*√(L:ℝ)))^2 := by
    rw [probReal_univ,one_mul,mul_pow,mul_pow,sq_sqrt (by positivity)]
    nlinarith only [he,show 0 ≤ (L:ℝ)*M^2 by positivity]
  have h := ballot_mass (fun b => spin_law b _) a (by positivity) hx (by linarith) hI hE
  rw [probReal_univ,one_mul] at h
  exact le_trans (le_of_eq (by ring)) h

#print axioms weighted_ballot
end KiwiLean.R007.Switch.Low
