import KiwiLean.R007.BallotEnergy
import KiwiLean.R007.FullPairedCharge

/-! # The whole unobserved packet has exchangeable signs at each site -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ}

def highStep (m : ℕ) (i : Fin w) := m+i.val+1

def tailPower (m : ℕ) (x : Fin w → ℕ) := ∑ i, ((highStep m i:ℝ)*x i)^2

theorem tail_spin_law (q : Tilt) (m : ℕ) (b : Fin w → Bool) :
    MeasurePreserving (spin b) (tailPairLaw q m w) (tailPairLaw q m w) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun v => ?_)⟩
  have he : spin b ⁻¹' {v} = {spin b v} := by
    ext z
    change spin b z = v ↔ z = spin b v
    exact ⟨fun h => by rw [←h,spin_involution],fun h => by rw [h,spin_involution]⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he,
    tailPairLaw,← Set.singleton_prod_singleton,← Set.singleton_prod_singleton,
    Measure.prod_prod,Measure.prod_prod]
  simp only [tailWingLaw,Measure.pi_singleton,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : b i <;> simp [spin,spins,h,mul_comm]

theorem tail_single {M : ℝ} (hM : 0 < M) (m : ℕ) (i : Fin w) :
    let μ := tailWingLaw (boltzTilt M hM) m w
    let F (x : Fin w → ℕ) := ((highStep m i:ℝ)*x i)^2
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ 2*M^2 := by
  intro μ F
  let G (j : Fin w) := geometricMeasure (geomSuccess (boltzTilt M hM) (m+j.val))
  let f (n : ℕ) := ((highStep m i:ℝ)*n)^2
  have he : MeasurePreserving (fun x : Fin w → ℕ => x i) μ (G i) := measurePreserving_eval G i
  have hi : Integrable f (G i) ∧ (∫ n, f n ∂G i) ≤ 2*M^2 :=
    single_energy hM (a:=m+i.val+1) (i:=m+i.val) le_rfl
  have hm : AEStronglyMeasurable f (G i) := (measurable_of_countable _).aestronglyMeasurable
  exact ⟨he.integrable_comp_of_integrable hi.1, (he.hasLaw.integral_comp hm).trans_le hi.2⟩

theorem tail_power_bound {M : ℝ} (hM : 0 < M) (m w : ℕ) :
    let μ := tailWingLaw (boltzTilt M hM) m w
    Integrable (tailPower m) μ ∧ (∫ x, tailPower m x ∂μ) ≤ 2*M^2*w := by
  intro μ
  have hi := fun (i : Fin w) (_ : i ∈ univ) => (tail_single hM m i).1
  unfold tailPower
  refine ⟨integrable_finsetSum univ hi,?_⟩
  rw [integral_finsetSum univ hi]
  apply (sum_le_sum (fun i _ => (tail_single hM m i).2)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem tail_energy (m : ℕ) (v : ArrayPair w) :
    energy (balStep (highStep m) v) ≤ tailPower m v.1 + tailPower m v.2 := by
  unfold energy tailPower
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold balStep
  push_cast
  nlinarith only [show 0 ≤ (highStep m i:ℝ)^2 * v.1 i * v.2 i by positivity]

theorem tail_rare {M : ℝ} (hM : 0 < M) (m w : ℕ) {A : ℝ} (ha : 0 < A) :
    (tailWingLaw (boltzTilt M hM) m w).real {v | A^2/24 ≤ tailPower m v} ≤
      48*M^2*w / A^2 := by
  obtain ⟨hi,he⟩ := tail_power_bound hM m w
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun v => show 0 ≤ tailPower m v from sum_nonneg fun _ _ => sq_nonneg _) hi (A^2/24)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,he]

#print axioms tail_spin_law
#print axioms tail_rare
end KiwiLean.R007.Switch.Low
