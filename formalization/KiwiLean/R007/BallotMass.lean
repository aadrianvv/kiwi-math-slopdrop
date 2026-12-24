import KiwiLean.R007.WeightedBallot

/-! # Averaging the ballot orbit, also valid after conditioning on total area -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal Classical Topology

variable {d : ℕ} {μ : Measure (ArrayPair d)} [IsFiniteMeasure μ]

theorem orbit_mass {B G : Set (ArrayPair d)} {R : ℝ}
    (inv : ∀ b, MeasurePreserving (spin b) μ μ)
    (h : ∀ v ∈ G, (2:ℝ)^d * R ≤ ∑ b, yes (spin b v ∈ B)) :
    μ.real G * R ≤ μ.real B := by
  let S (b : Fin d → Bool) := spin b ⁻¹' B
  let F (b : Fin d → Bool) := (S b).indicator (fun _ => (1:ℝ))
  have hi (b : Fin d → Bool) : Integrable (F b) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have he (b : Fin d → Bool) : (∫ v, F b v ∂μ) = μ.real B := by
    rw [show F b = _ from rfl,integral_indicator_const _ (Set.to_countable (S b)).measurableSet,
      smul_eq_mul,mul_one,measureReal_def,(inv b).measure_preimage
        (Set.to_countable B).measurableSet.nullMeasurableSet]
    rfl
  have hc : (∫ v, G.indicator (fun _ => (2:ℝ)^d * R) v ∂μ) ≤
      ∫ v, ∑ b, F b v ∂μ := by
    apply integral_mono ((integrable_const _).indicator (Set.to_countable G).measurableSet)
      (integrable_finsetSum _ (fun b _ => hi b))
    intro v
    have hF (b : Fin d → Bool) : F b v = yes (spin b v ∈ B) := by
      by_cases h' : spin b v ∈ B <;> simp [F,S,h',yes]
    simp_rw [hF]
    by_cases h' : v ∈ G
    · rw [Set.indicator_of_mem h']
      exact h v h'
    rw [Set.indicator_of_notMem h']
    exact sum_nonneg fun _ _ => yes_nonneg _
  rw [integral_indicator_const _ (Set.to_countable G).measurableSet,
    integral_finsetSum _ (fun b _ => hi b),smul_eq_mul] at hc
  simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [mul_left_comm] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

theorem ballot_mass (inv : ∀ b, MeasurePreserving (spin b) μ μ)
    (a : Fin d → ℕ) {A x : ℝ} (ha : 0 < A) (hx : 2 ≤ x) (hb : 2*x ≤ A)
    (hI : Integrable (fun v => energy (balStep a v)) μ)
    (hE : 24*(∫ v, energy (balStep a v) ∂μ) ≤ μ.real Set.univ * A^2) :
    μ.real Set.univ * (x/(16*A)) ≤ μ.real (ballot a x) := by
  let G := {v | 12 * energy (balStep a v) ≤ A^2}
  let H := {v | A^2/12 ≤ energy (balStep a v)}
  have hsub : Set.univ ⊆ G ∪ H := by
    intro v _
    by_cases h : v ∈ G
    · exact Or.inl h
    exact Or.inr (show A^2/12 ≤ energy (balStep a v) by
      unfold G at h; simp only [Set.mem_ofPred,not_le] at h; linarith)
  have he := (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le G H)
  have hh : A^2/12 * μ.real H ≤ ∫ v, energy (balStep a v) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun v => energy_nonneg _) hI _
  have hg : μ.real Set.univ / 2 ≤ μ.real G := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg A),hE,hh]
  have hxp : 0 ≤ x := by linarith
  apply le_trans _ (orbit_mass inv
    (fun v (hv : v ∈ G) => ballot_count a v ha hx hb hv))
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (by positivity))
  exact le_of_eq (by ring)

#print axioms ballot_mass
end KiwiLean.R007.Switch.Low
