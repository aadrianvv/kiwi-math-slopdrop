import KiwiLean.R007.MiddleDrift

/-! # Likelihood ratio for opposite tilts of the two independent wings -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ} {M t : ℝ}

theorem atom_compare {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    {A B : Set α} (h : ∀ x ∈ A, x ∈ B ∧ c*μ.real {x} ≤ ν.real {x}) :
    c*μ.real A ≤ ν.real B := by
  have he : ENNReal.ofReal c * μ A ≤ ν B := by
    rw [←Measure.tsum_indicator_apply_singleton μ A (Set.to_countable _).measurableSet,
      ←Measure.tsum_indicator_apply_singleton ν B (Set.to_countable _).measurableSet,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨hb,hh⟩ := h x hx
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hb]
      apply (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)).mp
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
      exact hh
    simp [Set.indicator_of_notMem hx]
  simpa only [measureReal_def,ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (measure_ne_top _ _) he

def rate (hM : 0 < M) {r : ℝ} (hr : 0 < r) := boltzTilt (M/r) (div_pos hM hr)

theorem site_law (hM : 0 < M) {r : ℝ} (hr : 0 < r) (i j : ℕ) :
    (geometricMeasure (geomSuccess (rate hM hr) i)).real {j} =
      (1-exp (-(r*cellSize M i))) * exp (-(r*cellSize M i)*j) := by
  rw [scalarAtom]
  change (1-exp (-1/(M/r))^(i+1))*exp (-1/(M/r))^((i+1)*j) = _
  rw [←exp_nat_mul,←exp_nat_mul]
  push_cast
  rw [show -1/(M/r) = -(r/M) by field_simp]
  unfold cellSize
  ring_nf

theorem site_pair (hM : 0 < M) (hp : 0 < 1-t) (hn : 0 < 1+t) (i x y : ℕ) :
    let atom (q : Tilt) (j : ℕ) := (geometricMeasure (geomSuccess q i)).real {j}
    atom (rate hM hp) x * atom (rate hM hn) y ≤
      exp (t*(cellSize M i*((x:ℝ)-y))) * (atom (boltzTilt M hM) x*atom (boltzTilt M hM) y) := by
  intro atom
  have h0 : rate hM zero_lt_one = boltzTilt M hM := by simp [rate]
  unfold atom
  rw [←h0,site_law,site_law,site_law,site_law]
  let z := cellSize M i
  have hh : (1-exp (-((1-t)*z)))*(1-exp (-((1+t)*z))) ≤ (1-exp (-(1*z)))^2 := by
    have hu : 2*exp (-(1*z)) ≤ exp (-((1-t)*z))+exp (-((1+t)*z)) := by
      have hl := add_le_add (add_one_le_exp (t*z)) (add_one_le_exp (-(t*z)))
      have hf := mul_le_mul_of_nonneg_left hl (exp_pos (-z)).le
      rw [mul_add (exp _) (exp _),←exp_add,←exp_add] at hf
      rw [show -((1-t)*z) = -z+t*z by ring,show -((1+t)*z) = -z+ -(t*z) by ring,one_mul]
      linarith
    have he : exp (-((1-t)*z))*exp (-((1+t)*z)) = exp (-(1*z))^2 := by
      rw [←exp_add,←exp_nat_mul]
      push_cast
      ring_nf
    nlinarith only [hu,he]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (1-exp (-(1*cellSize M i))),←sq,←exp_add,←exp_add,
    mul_left_comm (exp (t*_)) _ (exp _),←exp_add]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
  unfold z
  ring_nf

def separate (hM : 0 < M) (hp : 0 < 1-t) (hn : 0 < 1+t) (m w : ℕ) :=
  (tailWingLaw (rate hM hp) m w).prod (tailWingLaw (rate hM hn) m w)

theorem paired_atom (hM : 0 < M) (hp : 0 < 1-t) (hn : 0 < 1+t) (m : ℕ) (v : ArrayPair w) :
    (separate hM hp hn m w).real {v} ≤
      exp (t*∑ i, cellSize M (m+i.val)*((v.1 i:ℝ)-v.2 i)) *
        (tailPairLaw (boltzTilt M hM) m w).real {v} := by
  obtain ⟨x,y⟩ := v
  rw [separate,tailPairLaw,←Set.singleton_prod_singleton,measureReal_prod_prod,measureReal_prod_prod]
  simp only [measureReal_def,tailWingLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  rw [←prod_mul_distrib,←prod_mul_distrib,mul_sum,Real.exp_sum,←prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => site_pair hM hp hn _ _ _)

#print axioms paired_atom
end KiwiLean.R007.Switch.Low.Middle
