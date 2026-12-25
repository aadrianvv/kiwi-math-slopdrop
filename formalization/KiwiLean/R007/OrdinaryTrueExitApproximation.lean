import KiwiLean.R007.OrdinaryPermanentExitMinimum
import KiwiLean.R007.OrdinaryRightLawTransfer

/-! Replace every late integer Gibbs cut by a single fixed finite
right-cap test in the permanent marked experiment. The error is
relative to the retained wall, even in intersection with an arbitrary
dependent entrance event. The approximant is common to all small
deterministic displacements and all sequences at the same ratio. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

theorem lateRankClamp_tests {X : Type} {a : ℝ} {m : ℕ} (f : ℕ → ℕ → X → ℝ) :
    {z | ∀ k ∈ ordinaryLateRanks a m, 0 ≤ f k (lateRankClamp a m k) z} =
      {z | ∀ k ∈ ordinaryLateRanks a m, 0 ≤ f k k z} := by
  ext z
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [lateRankClamp_eq hk]

theorem ordinary_true_exit_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a η : ℝ} (ap : 0 < a) (au : a ≤ 1) (hp : 0 < η) :
    ∃ (p R : ℕ) (δ : ℝ), 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧ 0 < δ ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) → 0 < θ →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (mp : 0 < M n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ∈ ordinaryLateRanks a (m n), |b k| ≤ δ) →
      ∀ B : Set (PermanentSample Ω (m n)),
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms (m n))
      let F := permanentGibbsPair J hm mp lim
      |Q.real (B ∩ {z | ∀ k ∈ ordinaryLateRanks a (m n),
          0 ≤ -lowGap (M n) (F z) k / (sqrt 2 * sqrt ((m n : ℝ)+1)) - b k}) -
        Q.real (B ∩ {z | 0 ≤ shiftedExitMinimum J a θ p R (m n) z.1.1})| ≤ η * P.real A := by
  let δ := η * macroReserveFloor a / 24
  have floor : 0 < macroReserveFloor a := by unfold macroReserveFloor; positivity
  have dp : 0 < δ := by unfold δ; positivity
  have fee : 2 * (3 * δ) / macroReserveFloor a = η/4 := by
    unfold δ
    field_simp [floor.ne']
    ring
  obtain ⟨p,R,pp,ra,S⟩ := retained_exit_minimum_approximation law ap au dp
    (by positivity : 0 < η/4)
  refine ⟨p,R,δ,pp,ra,dp,?_⟩
  intro m M θ ml cap heat tp
  have grow : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ml
  have G := ml.eventually (true_macro_threshold_transport J law ap au (half_pos hp))
  filter_upwards [S ml cap heat tp,G,grow.eventually_ge_atTop (8/a),
    grow.eventually_gt_atTop (4/(a/8)^2)] with n approx thermal big late
  intro hm mp lim ι _ t h T time times levels b small B A Q F
  have big' : 8 ≤ a * ((m n : ℝ)+1) := by
    linarith only [(div_le_iff₀ ap).mp big,ap]
  have late' : 4 < (m n : ℝ) * (a/8)^2 := (div_lt_iff₀ (by positivity : 0 < (a/8)^2)).mp late
  have cost := approx t h time times levels b small
  have right := permanent_late_sign_replacement law A hm mp lim ap au big' late' b
    (by positivity : 0 ≤ 3 * δ) B cost
  let s := ordinaryLateRanks a (m n)
  have left := thermal hm mp lim t h time le_rfl times levels s (ordinary_late_nonempty au (m n))
    (lateRankClamp a (m n)) (lateRankClamp_ge a (m n)) b B
  dsimp only [s] at left
  have g := lateRankClamp_tests (a := a) (m := m n)
    (fun k j z => -lowGap (M n) (F z) j / (sqrt 2 * sqrt ((m n : ℝ)+1)) - b k)
  have w := lateRankClamp_tests (a := a) (m := m n)
    (fun k j (z : PermanentSample Ω (m n)) => -permanentNormalCut J (M n) j z - b k)
  rw [g,w] at left
  dsimp only at right
  rw [fee,abs_sub_comm] at right
  apply (abs_sub_le _ (Q.real (B ∩ {z | ∀ k ∈ s, 0 ≤ -permanentNormalCut J (M n) k z - b k})) _).trans
  apply (add_le_add left right).trans
  dsimp only [A]
  exact le_of_eq (by ring)

#print axioms ordinary_true_exit_approximation
end KiwiLean.R007.Gaussian
