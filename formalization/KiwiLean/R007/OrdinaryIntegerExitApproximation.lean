import KiwiLean.R007.OrdinaryTrueExitApproximation

/-! The original weak and shifted integer comparisons have a common
right-cap approximant. Use the same swapped orientation as the permanent
outer escape bound. The extra endpoint repeats the actual last rank. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox KiwiLean.R007.Switch
open KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

def ordinaryLateComparison (a : ℝ) (m : ℕ) (b : ℕ → ℝ) : Set (ArrayPair m) :=
  {v | ∀ k : ℕ, a * ((m : ℝ)+1) ≤ k → k ≤ m → b k ≤ rdgap k v}

def lateDisplacement (m : ℕ) (M : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (b (min k m) / M) / (sqrt 2 * sqrt ((m : ℝ)+1))

theorem ordinary_late_integer_iff {a M : ℝ} (mp : 0 < M) {m : ℕ}
    (inside : a * ((m : ℝ)+1) ≤ m) (b : ℕ → ℝ) (v : ArrayPair m) :
    v.swap ∈ ordinaryLateComparison a m b ↔
      ∀ k ∈ ordinaryLateRanks a m, 0 ≤
        -lowGap M v k / (sqrt 2 * sqrt ((m : ℝ)+1)) - lateDisplacement m M b k := by
  have pos : 0 < sqrt 2 * sqrt ((m : ℝ)+1) := by positivity
  have E (k : ℕ) : -lowGap M v k = rdgap k v.swap / M := by
    simp only [lowGap,rdgap,Prod.fst_swap,Prod.snd_swap,← neg_div,neg_sub]
  simp only [ordinaryLateComparison,mem_ofPred_eq,E,lateDisplacement,sub_nonneg,
    div_le_div_iff_of_pos_right pos,div_le_div_iff_of_pos_right mp]
  constructor
  · intro test k hk
    obtain ⟨lo,up⟩ := ordinary_late_rank_iff.mp hk
    by_cases h : k ≤ m
    · rw [min_eq_left h]
      exact test k lo h
    · have eq : k = m+1 := by omega
      rw [eq,last_true_gap,min_eq_right (Nat.le_succ m)]
      exact test m inside le_rfl
  · intro test k lo up
    have H := test k (ordinary_late_rank_iff.mpr ⟨lo,up.trans (Nat.le_succ m)⟩)
    rwa [min_eq_left up] at H

theorem late_displacement_small {m : ℕ} {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    (b : ℕ → ℝ) (bound : ∀ k ≤ m, |b k| ≤ m) (k : ℕ) :
    |lateDisplacement m M b k| ≤ 1 / sqrt ((m : ℝ)+1) := by
  have sp : 0 < sqrt ((m : ℝ)+1) := by positivity
  have high : |b (min k m)| / M ≤ 1 :=
    (div_le_one mp).mpr ((bound _ (min_le_right _ _)).trans lim)
  rw [lateDisplacement,abs_div,abs_div,abs_of_pos mp,
    abs_of_pos (by positivity : 0 < sqrt 2 * sqrt ((m : ℝ)+1))]
  exact (div_le_div_of_nonneg_right high (by positivity)).trans (one_div_le_one_div_of_le sp
    (le_mul_of_one_le_left sp.le Real.one_lt_sqrt_two.le))

theorem ordinary_integer_exit_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a η : ℝ} (ap : 0 < a) (au : a < 1) (hp : 0 < η) :
    ∃ p R : ℕ, 0 < p ∧ exp (-(R : ℝ)) ≤ a ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) → 0 < θ →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (mp : 0 < M n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ m n) →
      ∀ B : Set (PermanentSample Ω (m n)),
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (B ∩ (F ⁻¹' ordinaryLateComparison a (m n) b)) -
        Q.real (B ∩ {z | 0 ≤ shiftedExitMinimum J a θ p R (m n) z.1.1})| ≤ η * P.real A := by
  obtain ⟨p,R,δ,pp,ra,dp,S⟩ := ordinary_true_exit_approximation law ap au.le hp
  refine ⟨p,R,pp,ra,?_⟩
  intro m M θ ml cap heat tp
  have grow : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ml
  have decay : Tendsto (fun n => 1 / sqrt ((m n : ℝ)+1)) atTop (𝓝 0) := by
    have H : Tendsto (fun n => 1 / ((m n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp ml
    simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_zero] using H.sqrt
  filter_upwards [S ml cap heat tp,grow.eventually_ge_atTop (a/(1-a)),
    decay.eventually (gt_mem_nhds dp)] with n approx big close
  intro hm mp lim ι _ t h T time times levels b bound B A Q F
  have inside : a * ((m n : ℝ)+1) ≤ m n := by
    linarith only [(div_le_iff₀ (sub_pos.mpr au)).mp big]
  have target : F ⁻¹' ordinaryLateComparison a (m n) b = {z | ∀ k ∈ ordinaryLateRanks a (m n),
      0 ≤ -lowGap (M n) (permanentGibbsPair J hm mp lim z) k / (sqrt 2 * sqrt ((m n : ℝ)+1)) -
        lateDisplacement (m n) (M n) b k} := by
    ext z
    exact ordinary_late_integer_iff mp inside b _
  rw [target]
  exact approx hm mp lim t h time times levels (lateDisplacement (m n) (M n) b)
    (fun k _ => (late_displacement_small mp lim b bound k).trans close.le) B

#print axioms ordinary_late_integer_iff
#print axioms ordinary_integer_exit_approximation
end KiwiLean.R007.Gaussian
