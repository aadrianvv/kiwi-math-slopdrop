import KiwiLean.R418.GenuineComponentPalettes
import KiwiLean.R418.EndlessTriviality
import KiwiLean.R418.ComponentOrderExclusion
import KiwiLean.R418.LabelledAssemblyEndpoint
import KiwiLean.R418.PointwisePermutationClosure

/-! End-to-end labelled reduction. All three singleton consequences formerly obtained from BL now have constructive proofs
in the original action. BBH's entire EGF on the oligomorphic component quotient with finite
lower rate and no parameter-defined singleton order is still explicit and is not installed
as a Lean axiom. All other
inputs of §§3–7 (finite transport, parameter order obstruction, actual
component assembly, uniform local rates and the root-limit step) are
constructed. This is intentionally not an unconditional Cameron badge. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*} [Infinite α]

/-- The finite component quotient is an actual polynomial, not part of
BBH's infinite-degree classification hypothesis. -/
theorem finite_degree_tuple_series {β : Type*} [Finite β] (Q : Subgroup (Equiv.Perm β)) (z : ℝ≥0) :
    Summable (fun k : ℕ => tupleOrbitSeq Q β k*z^k) := by
  apply summable_of_ne_finset_zero (s:=Finset.range (Nat.card β+1))
  intro k hk
  have beyond : Nat.card β<k := by simpa only [Finset.mem_range,not_lt,Nat.add_one_le_iff] using hk
  let : IsEmpty (TupleOrbits Q β k) := ⟨fun o => beyond.not_ge (by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective o.out o.out.injective)⟩
  simp [tupleOrbitSeq]

/-- The outstanding BBH implication on the genuine infinite component
quotient, not on the original sequence. -/
def QuotientStableClassificationInput (G : Subgroup (Equiv.Perm α)) : Prop :=
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  Infinite (GenuineComponents G ℚ) → (¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
        (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j) →
      (liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) → ∀r : ℝ≥0, Summable (fun k : ℕ=>tupleOrbitSeq Q (GenuineComponents G ℚ) k*r^k)

/-- The remaining BBH input is phrased on the genuine closed component
permutation group, not on the original sequence whose convergence is
to be proved. The singleton-order exclusion premise of BBH is discharged
from the actual finite original rate. -/
theorem labelled_limit_from_singleton_and_quotient_classification
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (triviality : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤ →
      ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → EndlessTrivial G I)
    (classification : QuotientStableClassificationInput G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) := by
  apply root_rate_limit_of_series
  intro r hr
  let A := liminf (rootRate (tupleOrbitSeq G α)) atTop
  have finite : A≠⊤ := ne_of_lt (hr.trans_le le_top)
  have ar : A.toNNReal<r := by rw [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]; exact hr
  have rp : 0<r := bot_le.trans_lt ar
  have az : (A.toNNReal:ℝ)*((r⁻¹ : ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from rp)]
    exact_mod_cast ar
  let singleton : AssemblySingletonInputs G :=
    ⟨fun I ind => finite_labelled_liminf_one_cut G oligo finite I ind,triviality finite⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have none : ¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
      (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j := by
    rintro ⟨k,a,U,ψ,sort⟩
    exact finite (component_order_implies_liminf_top G oligo Q contains a U ψ sort)
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≤A := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ bot_le
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have closeEntire (z : ℝ≥0) : Summable (fun k : ℕ=>tupleOrbitSeq Q (GenuineComponents G ℚ) k*z^k) := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with h|h
    · let : Finite (GenuineComponents G ℚ) := h
      exact finite_degree_tuple_series Q z
    · exact classification h none (qlow.trans_lt (lt_top_iff_ne_top.mpr finite)).ne z
  have entire (z : ℝ≥0) : Summable (fun k : ℕ=>tupleOrbitSeq ρ.range (GenuineComponents G ℚ) k*z^k) :=
    (closeEntire z).congr (fun k=>by rw [tupleOrbitSeq,tupleOrbitSeq,finiteAgreement_count])
  have qfin (k) : Finite (TupleOrbits ρ.range (GenuineComponents G ℚ) k) := by
    let : Finite (TupleOrbits G α k) := oligo k
    let e := (component_tuple_orbits_embed G ℚ ρ.range le_rfl k).some
    exact Finite.of_injective e e.injective
  have S := assembled_labelled_series G π ρ (fun _ _=>rfl) oligo qfin (fun j=>tupleAllowance G α j+1)
    (genuine_tuple_colours G singleton oligo finite) entire r⁻¹ (local_tuple_allowance_series G r⁻¹ az)
  simpa only [div_eq_mul_inv,inv_pow] using S

/-- No BBH/classification assumption at all if there are finitely many
genuine components. The remaining singleton input here is only the
endless-triviality implication. -/
theorem labelled_limit_finite_components (G : Subgroup (Equiv.Perm α)) [Finite (GenuineComponents G ℚ)]
    (oligo : ∀n, Finite (TupleOrbits G α n))
    (triviality : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤ →
      ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → EndlessTrivial G I) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) := by
  apply labelled_limit_from_singleton_and_quotient_classification G oligo triviality
  intro infinite
  exact ((not_infinite_iff_finite.mpr (inferInstance : Finite (GenuineComponents G ℚ))) infinite).elim

/-- All three former BL singleton hypotheses are now instantiated by
the actual finite-rate orbit criteria. Only the BBH implication on the
infinite component quotient remains external. -/
theorem labelled_limit_from_quotient_classification
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : QuotientStableClassificationInput G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) :=
  labelled_limit_from_singleton_and_quotient_classification G oligo
    (fun growth I ind => finite_labelled_liminf_endless_trivial G oligo growth I ind) classification

/-- Genuine labelled Cameron limit for every action with finitely many
persistent-patch components; no outside structural hypothesis remains. -/
theorem labelled_limit_of_finitely_many_components
    (G : Subgroup (Equiv.Perm α)) [Finite (GenuineComponents G ℚ)]
    (oligo : ∀n, Finite (TupleOrbits G α n)) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) :=
  labelled_limit_finite_components G oligo (fun growth I ind => finite_labelled_liminf_endless_trivial G oligo growth I ind)

#print axioms labelled_limit_from_quotient_classification
#print axioms labelled_limit_of_finitely_many_components
#print axioms labelled_limit_finite_components
#print axioms labelled_limit_from_singleton_and_quotient_classification
end KiwiLean.R418
