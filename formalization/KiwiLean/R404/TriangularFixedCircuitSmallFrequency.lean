import KiwiLean.R404.TriangularFixedCircuitTranslatedLaw
import KiwiLean.R404.TriangularAnnularPhaseGap
import KiwiLean.R404.ReservoirQuadraticCertificate

/-! Quadratic damping at small scaled frequencies, for the literal
strict interior count of any fixed candidate. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem exists_fixedInterior_small_frequency {K k c : ℝ} (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) :
    ∃ a > 0, ∃ u₀ > 0, ∀ {l : ℕ}, 20 ≤ l →
      ∀ (C : AnnularCandidate 0 l) {seed : Site}, seed ∈ C.boundary →
      ∀ (p : Set.Icc (0:ℝ) 1),
      (∀ z, c ≤ (siteLaw p).real (closedCircuitRSWEvent z l)) →
      (∀ L : ℕ, 0 < L → L ≤ 3*l →
        (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) →
      k*((3*l : ℕ):ℝ)^(-armExponent) ≤
        (siteLaw p).real {ω | ((3*l : ℕ):ℝ≥0∞) ≤ clusterRadius ω} →
      ∀ u : ℝ, |u| ≤ u₀ →
      ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
        Real.exp (-a*u^2) := by
  let b := fisherModerateLower k
  let B := fisherModerateUpper K k
  let δ := resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2
  let a := (2/π*b)^2 * δ /(4*(1+1/c))
  let u₀ := π/(B+1)
  have hb : 0 < b := fisherModerateLower_pos hk
  have hB : 0 < B := fisherModerateUpper_pos hK hk
  have hδ : 0 < δ := by
    have hm := coreFirstConstant_pos hk
    have hS := coreSecondConstant_pos K
    unfold δ resamplingSuccess
    positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  refine ⟨a,ha,u₀,hu₀,?_⟩
  intro l hl C seed hs p hRSW hUpper hLower u hu
  let z : Site := ((l:ℤ)+1,0)
  have h0 : 0 ∉ boxAround z l := by
    rw [boxAround_eq_prod]
    intro H
    have hh := H.1.1
    change (l:ℤ)+1-(l:ℤ) ≤ 0 at hh
    omega
  let G := C.translatedSingleGeometry z h0
  let L : ℝ := (l:ℝ)^volumeExponent
  let θ := u/L
  have hL : 0 < L := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < l by omega)) _
  have habs : |θ| * L = |u| := by
    unfold θ
    rw [abs_div,abs_of_pos hL,div_mul_cancel₀ _ hL.ne']
  have hbLo : b * |u| ≤ |θ| * ((coreFirstConstant k/2)*(l:ℝ)^volumeExponent) := by
    change b * |u| ≤ |θ| * (b*L)
    rw [mul_left_comm,habs]
  have hBHi : |θ| * (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
      (l:ℝ)^volumeExponent) ≤ π := by
    change |θ| * (B*L) ≤ π
    rw [mul_left_comm,habs]
    have huB : |u| * (B+1) ≤ π := (le_div_iff₀ (by positivity : 0 < B+1)).mp hu
    nlinarith [abs_nonneg u]
  have H := G.wiredMassLaw_phaseCoupling_from_RSW_and_originArm (i := ()) hl z p
    (C.translatedInterior_subset_box z) (C.box_subset_translatedInterior hl)
    (fun _ hx => C.translatedBoundary_far hx) hc hK hk (hRSW z) hUpper hLower hbLo hBHi
  have H' := phase_gap_quadratic_of_certificate (by positivity : 0 ≤ b * |u|)
    (by positivity : 0 ≤ 1/c) H
  change ‖∫ k, latticePhase θ k ∂G.wiredMassLaw () p‖ ≤ _ at H'
  rw [← C.fixedInteriorCount_law_eq_wiredMassLaw h0 hs p,integral_map
    (C.measurable_fixedInteriorCount seed).aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at H'
  refine H'.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [a,δ]
  rw [← sq_abs u]
  ring_nf
  exact le_rfl

#print axioms exists_fixedInterior_small_frequency
end KiwiLean.R404.Triangular
