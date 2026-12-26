import KiwiLean.R007.LowCharge
import KiwiLean.R007.PacketSmooth

/-! # Exact area after observing low counts -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

theorem real_sections {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (α × β)) :
    (μ.prod ν).real S = ∫ x, ν.real {y | (x,y) ∈ S} ∂μ := by
  let F := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable F (μ.prod ν) :=
    (integrable_const _).indicator (Set.to_countable S).measurableSet
  have he : (μ.prod ν).real S = ∫ z, F z ∂μ.prod ν := by
    rw [show F = _ from rfl,integral_indicator_const _ (Set.to_countable S).measurableSet]
    simp
  rw [he,integral_prod F hi]
  apply integral_congr_ae
  filter_upwards with x
  let A := {y | (x,y) ∈ S}
  change (∫ y, A.indicator (fun _ => (1:ℝ)) y ∂ν) = ν.real A
  rw [integral_indicator_const _ (Set.to_countable A).measurableSet]
  simp

theorem sections_integrable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : α → Set β) :
    Integrable (fun x => ν.real (S x)) μ := by
  apply (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

variable {m w : ℕ}
def completion (q : Tilt) (m w n : ℕ) (u : ArrayPair m) :=
  (tailPairLaw q m w).real {v | sizeOfArrays (m+w) (extendPair u v) = n}

theorem completion_int (q : Tilt) (m w n : ℕ) :
    Integrable (completion q m w n) (pairLaw q m) :=
  sections_integrable _ _ _

theorem fiber_int (q : Tilt) (m w n : ℕ) :
    (pairLaw q (m+w)).real (sizeFiber n (m+w)) =
      ∫ u, completion q m w n u ∂pairLaw q m := by
  rw [measureReal_def,←(append_wing_pair_law q m w).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def,real_sections]
  rfl

theorem append_size (u : ArrayPair m) (v : ArrayPair w) :
    sizeOfArrays (m+w) (extendPair u v) = blockCharge (m+1) v.2 +
      ((m+w)^2 + blockCharge (m+1) v.1 + charge u) := by
  have hx (x : Fin m → ℕ) (y : Fin w → ℕ) :
      arrayMass (Fin.append x y) = arrayMass x + blockCharge (m+1) y := by
    unfold arrayMass blockCharge
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega
  simp only [sizeOfArrays,extendPair,hx,charge]
  ring

def ticket (q : Tilt) (n : ℕ) (u : ArrayPair m) (x : Fin w → ℕ) :=
  offsetPrice (packetLaw q m w) n ((m+w)^2 + blockCharge (m+1) x + charge u)

theorem ticket_eq (q : Tilt) (n : ℕ) (u : ArrayPair m) (x : Fin w → ℕ) :
    ticket q n u x = (tailWingLaw q m w).real
      {y | sizeOfArrays (m+w) (extendPair u (x,y)) = n} := by
  rw [ticket,offsetPrice,measureReal_def,←(packet_charge_law q m w).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  simp_rw [append_size]
  rfl

theorem ticket_int (q : Tilt) (n : ℕ) (u : ArrayPair m) :
    Integrable (ticket q n u) (tailWingLaw q m w) := by
  change Integrable (fun x => ticket q n u x) _
  simp_rw [ticket_eq]
  exact sections_integrable _ _ _

theorem completion_eq (q : Tilt) (m w n : ℕ) (u : ArrayPair m) :
    completion q m w n u = ∫ x, ticket q n u x ∂tailWingLaw q m w := by
  rw [completion,tailPairLaw,real_sections]
  simp_rw [ticket_eq]
  rfl

theorem completion_smooth :
    ∀ᶠ N : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {m w : ℕ}, 2*N ≤ w →
      ((m+2*N:ℕ):ℝ) ≤ M → ∀ n : ℕ, ∀ u v : ArrayPair m,
      (N:ℝ)^3 * (completion (boltzTilt M hM) m w n u -
        completion (boltzTilt M hM) m w n v) ≤ smoothC * |(charge u:ℝ)-charge v| := by
  filter_upwards [packet_smooth] with N h
  intro M hM m w hw hm n u v
  let q := boltzTilt M hM
  rw [completion_eq,completion_eq,←integral_sub (ticket_int q _ _) (ticket_int q _ _),
    ←integral_const_mul]
  have hl (x : Fin w → ℕ) : (N:ℝ)^3 * (ticket q n u x - ticket q n v x) ≤
      smoothC * |(charge u:ℝ)-charge v| := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    apply le_trans (h hM hw hm n _ _)
    push_cast
    rw [add_sub_add_left_eq_sub]
  apply (integral_mono (((ticket_int q _ _).sub (ticket_int q _ _)).const_mul _)
    (integrable_const _) hl).trans_eq
  simp

#print axioms completion_smooth
end KiwiLean.R007.Switch.Low
