import KiwiLean.R007.TailBallot
import KiwiLean.R007.TailReserve

/-! # The unobserved signed packet can meet the exact area while passing its ballot -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w N : ℕ} {M A : ℝ}

def finishes (n : ℕ) (u : ArrayPair m) (w : ℕ) : Set (ArrayPair w) :=
  {v | sizeOfArrays (m+w) (extendPair u v) = n}

theorem first_rare (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (ha : 0 < A) (n : ℕ) (u : ArrayPair m) :
    (tailPairLaw (boltzTilt M hM) m w).real
      {v | v ∈ finishes n u w ∧ A^2/24 ≤ tailPower m v.1} ≤
      ticketCap N * (48*M^2*w / A^2) := by
  let q := boltzTilt M hM
  let μ := tailWingLaw q m w
  let B := {x : Fin w → ℕ | A^2/24 ≤ tailPower m x}
  let E (x : Fin w → ℕ) := {y | (x,y) ∈ finishes n u w ∧ x ∈ B}
  have bound (x : Fin w → ℕ) : μ.real (E x) ≤ B.indicator (fun _ => ticketCap N) x := by
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
      have h' := ticket_bound hM hN hw hm n u x
      rw [ticket_eq] at h'
      exact le_trans (measureReal_mono (fun _ hy => hy.1)) h'
    rw [Set.indicator_of_notMem h]
    have he : E x = ∅ := Set.eq_empty_of_forall_notMem fun _ hy => h hy.2
    rw [he,measureReal_empty]
  rw [tailPairLaw,real_sections]
  have hi := (integrable_const (μ:=μ) (ticketCap N)).indicator (Set.to_countable B).measurableSet
  apply (integral_mono (sections_integrable μ μ E) hi bound).trans
  rw [integral_indicator_const _ (Set.to_countable B).measurableSet,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (tail_rare hM m w ha) (ticketCap_nonneg _)

theorem tail_good (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (ha : 0 < A) (n : ℕ) (u : ArrayPair m) :
    let q := boltzTilt M hM
    completion q m w n u ≤ (tailPairLaw q m w).real
      {v | v ∈ finishes n u w ∧ 12 * energy (balStep (highStep m) v) ≤ A^2} +
        2*(ticketCap N * (48*M^2*w / A^2)) := by
  intro q
  let B := {v : ArrayPair w | v ∈ finishes n u w ∧ A^2/24 ≤ tailPower m v.1}
  let G := {v | v ∈ finishes n u w ∧ 12 * energy (balStep (highStep m) v) ≤ A^2}
  let μ := tailPairLaw q m w
  have he : μ.real (Prod.swap ⁻¹' B) = μ.real B := by
    have H : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
    exact congrArg ENNReal.toReal (H.measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet)
  have hs : finishes n u w ⊆ G ∪ (B ∪ Prod.swap ⁻¹' B) := by
    intro v hv
    by_cases h : 12 * energy (balStep (highStep m) v) ≤ A^2
    · exact Or.inl ⟨hv,h⟩
    right
    by_cases h1 : A^2/24 ≤ tailPower m v.1
    · exact Or.inl ⟨hv,h1⟩
    right
    refine ⟨?_,show A^2/24 ≤ tailPower m v.2 by linarith [tail_energy m v]⟩
    simp only [finishes,Set.mem_ofPred,append_size,Prod.fst_swap,Prod.snd_swap] at hv ⊢
    omega
  have h := first_rare hM hN hw hm ha n u
  apply (measureReal_mono (μ:=μ) hs).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_union_le _ _).trans
  rw [he,two_mul]
  exact add_le_add h h

theorem paid_ballot (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (ha : 0 < A) (n : ℕ) (u : ArrayPair m)
    {x : ℝ} (hx : 2 ≤ x) (hb : 2*x ≤ A) :
    let q := boltzTilt M hM
    (completion q m w n u - 2*(ticketCap N * (48*M^2*w / A^2))) * (x/(8*A)) ≤
      (tailPairLaw q m w).real (finishes n u w ∩ ballot (highStep m) x) := by
  intro q
  have hp : 0 ≤ x := by linarith
  apply (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (tail_good hM hN hw hm ha n u))
    (by positivity : 0 ≤ x/(8*A))).trans
  apply orbit_mass (tail_spin_law q m)
  intro v hv
  apply (ballot_count _ v ha hx hb hv.2).trans
  apply sum_le_sum
  intro b _
  apply yes_mono
  intro h
  refine ⟨?_,h⟩
  have hs := hv.1
  simp only [finishes,Set.mem_ofPred,append_size] at hs ⊢
  have he : blockCharge (m+1) (spin b v).1 + blockCharge (m+1) (spin b v).2 =
      blockCharge (m+1) v.1 + blockCharge (m+1) v.2 := by
    unfold blockCharge
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h' : b i <;> simp [spin,spins,h',add_comm]
  omega

#print axioms paid_ballot
end KiwiLean.R007.Switch.Low
