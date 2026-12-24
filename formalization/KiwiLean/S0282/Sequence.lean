module

public import KiwiLean.S0282.Explicit
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace KiwiLean.S0282

open Filter Topology
open scoped BigOperators Pointwise

noncomputable section

noncomputable def explicitChoice (k : ℕ) : ExplicitShellConstruction (k + 200) :=
  (exists_explicitShellConstruction (D := k + 200) (by omega)).some

def seqA (k : ℕ) : Finset ℤ := explicitA (explicitChoice k)

def seqS (k : ℕ) : Finset ℤ := explicitS (explicitChoice k)

def seqN (k : ℕ) : ℕ := explicitN (explicitChoice k)

def seqMass (k : ℕ) : ℝ :=
  (integerWeightedMass (seqA k) (seqS k) : ℝ) / (seqN k : ℝ) ^ 2

def seqD (k : ℕ) : ℝ := ((k + 200 : ℕ) : ℝ)

lemma seqN_lower (k : ℕ) : (k + 200) ^ ((k + 200) ^ 10) ≤ seqN k := by
  exact explicit_n_lower (explicitChoice k) (by omega)

lemma seqN_pos (k : ℕ) : 0 < seqN k :=
  lt_of_lt_of_le (by positivity) (seqN_lower k)

lemma seqMass_lower (k : ℕ) :
    1 - 8 * (4 / (seqD k) ^ 2 + 1 / (seqD k)) ≤ seqMass k := by
  exact explicit_mass_lower_simple (explicitChoice k) (by omega)

lemma seqMass_upper (k : ℕ) : seqMass k ≤ 1 := by
  exact (explicit_mass_bounds (explicitChoice k) (by omega)).2

lemma seqSumset_card_le (k : ℕ) :
    (seqA k + seqA k).card ≤ 5 ^ ((k + 200) ^ 10) * seqN k := by
  simpa only [seqA, seqN] using
    (explicit_sumset_card_le_mul (explicitChoice k) (by omega))

set_option linter.constructorNameAsVariable false in
lemma seqA_threeAP {k : ℕ} {x z u : ℤ}
    (hx : x ∈ seqA k) (hz : z ∈ seqA k) (hu : u ∈ seqA k)
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  simp only [seqA, explicitA, explicitVectorCell] at hx hz hu
  with_reducible exact (explicitChoice k).construction.ap_embeddedCell x z u hx hz hu he

set_option linter.constructorNameAsVariable false in
lemma seqS_threeAP {k : ℕ} {x z u : ℤ}
    (hx : x ∈ seqS k) (hz : z ∈ seqS k) (hu : u ∈ seqS k)
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  simp only [seqS, explicitS, explicitVectorCell] at hx hz hu
  with_reducible exact (explicitChoice k).construction.ap_embeddedSums x z u hx hz hu he

lemma seqS_subset_sumset (k : ℕ) : seqS k ⊆ seqA k + seqA k := by
  simpa only [seqS, seqA] using (explicitS_subset_sumset (explicitChoice k))

lemma seqN_tendsto_atTop : Tendsto seqN atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  have hbk : b ≤ k + 200 := by omega
  have hpow : k + 200 ≤ (k + 200) ^ ((k + 200) ^ 10) :=
    Nat.le_pow (by positivity)
  exact hbk.trans (hpow.trans (seqN_lower k))

lemma seqD_tendsto_atTop : Tendsto seqD atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (200 : ℝ)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold seqD
  simp only [Nat.cast_add, Nat.cast_ofNat]
  exact h

lemma seqMass_tendsto_one : Tendsto seqMass atTop (nhds 1) := by
  have hInv : Tendsto (fun k ↦ 1 / seqD k) atTop (nhds 0) :=
    seqD_tendsto_atTop.const_div_atTop 1
  have hSq : Tendsto (fun k ↦ 4 / (seqD k) ^ 2) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hInv.pow 2).const_mul 4
  have hSum : Tendsto (fun k ↦ 4 / (seqD k) ^ 2 + 1 / seqD k) atTop (nhds 0) := by
    simpa using hSq.add hInv
  have hLower : Tendsto (fun k ↦ 1 - 8 * (4 / (seqD k) ^ 2 + 1 / seqD k))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hSum.const_mul 8)
  have hUpper : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    (Filter.Eventually.of_forall seqMass_lower) (Filter.Eventually.of_forall seqMass_upper)

end

end KiwiLean.S0282
