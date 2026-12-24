import KiwiLean.R007.HarrisEvent
import KiwiLean.R007.SignWitness

/-! # A ballot bound for arbitrary nonnegative weighted charge increments -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal Classical Topology

variable {d : ℕ}

def balStep (a : Fin d → ℕ) (v : ArrayPair d) (i : Fin d) : ℤ :=
  (a i:ℤ)*((v.2 i:ℤ) - v.1 i)

def ballot (a : Fin d → ℕ) (x : ℝ) : Set (ArrayPair d) :=
  {v | ∀ w : Fin d → ℝ, (∀ i, 0 ≤ w i) → Antitone w → (∀ i, w i ≤ 1) →
    0 ≤ x + ∑ i, w i * (balStep a v i:ℝ)}

theorem ballot_increasing (a : Fin d → ℕ) (x : ℝ) : Increasing (ballot a x) := by
  intro u v h1 h2 h w hw hm hc
  apply (h w hw hm hc).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply Int.cast_le.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub (by exact_mod_cast h2 i)
    (by exact_mod_cast h1 i)) (by positivity : 0 ≤ (a i:ℤ))

def spin (b : Fin d → Bool) (v : ArrayPair d) := spins v (fun i => b i.rev)

theorem spin_involution (b : Fin d → Bool) (v : ArrayPair d) : spin b (spin b v) = v :=
  spins_involution _ _

theorem spin_law (b : Fin d → Bool) (q : Tilt) :
    MeasurePreserving (spin b) (pairLaw q d) (pairLaw q d) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun v => ?_)⟩
  have he : spin b ⁻¹' {v} = {spin b v} := by
    ext z
    change spin b z = v ↔ z = spin b v
    exact ⟨fun h => by rw [←h,spin_involution],fun h => by rw [h,spin_involution]⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (pairLaw q d).real {spin b v} = (pairLaw q d).real {v}
  rw [pairLaw_atom,pairLaw_atom]
  have hs : sizeOfArrays d (spin b v) = sizeOfArrays d v := spins_area _ _
  unfold sizeOfArrays at hs
  rw [show arrayMass (spin b v).1 + arrayMass (spin b v).2 =
    arrayMass v.1 + arrayMass v.2 by omega]

theorem ballot_count (a : Fin d → ℕ) (v : ArrayPair d)
    {A x : ℝ} (ha : 0 < A) (hx : 2 ≤ x) (hb : 2*x ≤ A)
    (hv : 12 * energy (balStep a v) ≤ A^2) :
    (2:ℝ)^d * (x/(8*A)) ≤ ∑ b : Fin d → Bool, yes (spin b v ∈ ballot a x) := by
  let L := ⌊x⌋₊
  have hp : (L:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hl : x < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : x/2 ≤ (L:ℝ) := by linarith
  have hs : (paths (balStep a v) L:ℝ) ≤
      ∑ b : Fin d → Bool, yes (spin b v ∈ ballot a x) := by
    rw [paths,Nat.cast_sum]
    apply sum_le_sum
    intro b _
    split
    · rename_i h
      rw [yes_true,Nat.cast_one]
      intro w hw hm hc
      have h1 := safe_real _ _ _ h w 1 zero_le_one hw hm hc
      have he (i : Fin d) : signStep (balStep a v i) (b i) = balStep a (spin b v) i := by
        cases hh : b i <;> simp [spin,spins,signStep,balStep,hh]; ring
      simp only [Int.cast_natCast,mul_one,he] at h1
      exact h1.trans (add_le_add hp le_rfl)
    · rw [Nat.cast_zero]
      exact yes_nonneg _
  apply le_trans _ hs
  apply le_of_mul_le_mul_right _ (pow_pos ha 3)
  apply le_trans _ (cubic_ballot (balStep a v) L ha.le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : A^2/2 ≤ A^2 - 3*energy (balStep a v) - (L:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) L) hp 2,
      pow_le_pow_left₀ (show 0 ≤ 2*x by linarith) hb 2]
  apply le_trans _ (mul_le_mul hh he (by positivity) (by positivity))
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sq_nonneg A)]

#print axioms spin_law
#print axioms ballot_count
end KiwiLean.R007.Switch.Low
