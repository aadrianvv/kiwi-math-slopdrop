import KiwiLean.R007.OrdinaryTiltedMinimum

/-! The integer comparison and the signed terminal area test can be
replaced together in the presence of the entrance and the area sum. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch.Low
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

theorem tilted_minimum_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ r d : ℝ) (p R m : ℕ) :
    Measurable (tiltedMinimum J a θ r d p R m) := by
  apply finite_min_meas (Finset.univ : Finset (Fin (p+1))) Finset.univ_nonempty
    (fun i z => -(shiftedExitPairRead J R (exp (-(R:ℝ))) θ (ordinaryExitPoint a i) m z +
      exitOffset a θ r d i))
  intro i
  exact ((((eval_meas J _).comp measurable_fst).add
    ((eval_meas J _).comp measurable_snd)).add_const _).neg

theorem tilted_integer_exit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a η θ : ℝ} (ap : 0 < a) (au : a < 1) (hp : 0 < η) (tp : 0 < θ) (r d : ℝ) :
    ∃ p R : ℕ, 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (mp : 0 < M n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ B : Set (PermanentSample Ω (m n)),
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (B ∩ (F ⁻¹' tiltedExit a (M n) r d (m n))) -
        Q.real (B ∩ {z | 0 ≤ tiltedMinimum J a θ r d p R (m n) z.1.1})| ≤ η * P.real A := by
  let δ := η * macroReserveFloor a / 32
  have floor : 0 < macroReserveFloor a := by unfold macroReserveFloor; positivity
  have dp : 0 < δ := by unfold δ; positivity
  have fee : 2 * (4 * δ) / macroReserveFloor a = η/4 := by
    unfold δ
    field_simp [floor.ne']
    ring
  obtain ⟨p,R,pp,ra,S⟩ := retained_tilted_minimum law ap au dp (by positivity : 0 < η/4) tp r d
  refine ⟨p,R,pp,ra,?_⟩
  intro m M ml cap heat
  have grow : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ml
  have G := ml.eventually (true_macro_threshold_transport J law ap au.le (half_pos hp))
  filter_upwards [S ml cap heat,G,grow.eventually_ge_atTop (8/a),
    grow.eventually_gt_atTop (4/(a/8)^2),grow.eventually_ge_atTop (a/(1-a))]
    with n approx thermal big late large
  intro hm mp lim ι _ t h T time times levels B A Q F
  have big' : 8 ≤ a * ((m n : ℝ)+1) := by
    linarith only [(div_le_iff₀ ap).mp big,ap]
  have late' : 4 < (m n : ℝ) * (a/8)^2 := (div_lt_iff₀ (by positivity : 0 < (a/8)^2)).mp late
  have inside : a * ((m n : ℝ)+1) ≤ m n := by
    linarith only [(div_le_iff₀ (sub_pos.mpr au)).mp large]
  let b := exitDisplacement (m n) (M n) r d
  let s := ordinaryLateRanks a (m n)
  have left := thermal hm mp lim t h time le_rfl times levels s (ordinary_late_nonempty au.le (m n))
    (lateRankClamp a (m n)) (lateRankClamp_ge a (m n)) b B
  dsimp only [s] at left
  let U := tiltedMinimum J a θ r d p R (m n)
  let V := fun z => lateMinimum au.le (m n) (fun k => ordinaryFullExitPair J (m n) (M n) k z) b
  let L := fun z : PermanentSample Ω (m n) => z.1.1
  have lawL : MeasurePreserving L Q ((P.restrict A).prod P) :=
    measurePreserving_fst.comp measurePreserving_fst
  have me : MeasurableSet {z | 4 * δ < |V z - U z|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((ordinary_full_minimum_meas J au.le hm (M n) b).sub (tilted_minimum_meas J a θ r d p R (m n))))
  have right := scalar_sign_replacement Q (U ∘ L) (V ∘ L) B (by positivity : 0 ≤ 4 * δ)
    ((lawL.measureReal_preimage me.nullMeasurableSet).trans_le (approx t h time times levels))
    (ordinary_late_minimum_strip law A hm mp lim ap au.le big' late' b (by positivity))
  have g : {z | ∀ k ∈ ordinaryLateRanks a (m n), 0 ≤
      -lowGap (M n) (permanentGibbsPair J hm mp lim z) (lateRankClamp a (m n) k) /
        (sqrt 2 * sqrt ((m n : ℝ)+1)) - b k} = F ⁻¹' tiltedExit a (M n) r d (m n) := by
    rw [lateRankClamp_tests (fun k j z => -lowGap (M n) (permanentGibbsPair J hm mp lim z) j /
      (sqrt 2 * sqrt ((m n : ℝ)+1)) - b k)]
    ext z
    exact (tilted_exit_iff mp inside r d _).symm
  have w : {z : PermanentSample Ω (m n) | ∀ k ∈ ordinaryLateRanks a (m n),
      0 ≤ -permanentNormalCut J (M n) (lateRankClamp a (m n) k) z - b k} = {z | 0 ≤ (V ∘ L) z} := by
    rw [lateRankClamp_tests (fun k j (z : PermanentSample Ω (m n)) => -permanentNormalCut J (M n) j z - b k)]
    ext z
    simp only [V,L,Function.comp_apply,lateMinimum,Finset.le_inf'_iff,ordinary_full_exit_permanent J hm]
  rw [g,w] at left
  rw [fee,abs_sub_comm] at right
  apply (abs_sub_le _ (Q.real (B ∩ {z | 0 ≤ (V ∘ L) z})) _).trans
  apply (add_le_add left right).trans
  dsimp only [A]
  exact le_of_eq (by ring)

#print axioms tilted_integer_exit
end KiwiLean.R007.Gaussian
