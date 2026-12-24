import KiwiLean.R418.GenuineComponentPalettes
import KiwiLean.R418.EndlessTriviality
import KiwiLean.R418.ComponentOrderExclusion
import KiwiLean.R418.UnlabelledAssemblyEndpoint

/-! The unlabelled Cameron limit conditional on the cited independent
classification implication for the actual *component quotient action*. When using
the literature's countable-domain classification one first passes to the genuine
countable orbit trace; the conditional reduction itself does not impose countability.
All summability and twisting steps concern the real original set orbits. This
statement does not assert that the classification itself is proved here. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- The nontrivial structural input is needed only for an infinite genuine
component quotient whose own normalized lower tuple rate is finite
and whose singleton points cannot be ordered by a formula with finitely
many parameters. Finiteness of the lower rate and exclusion of that order are
deduced from the original hypotheses, not postulated at the Cameron endpoint.
After countable trace reduction the structure implication is required only in
countably infinite degree. -/
def QuotientCellularClassificationInput (G : Subgroup (Equiv.Perm α)) : Prop :=
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  Infinite (GenuineComponents G ℚ) → (¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
        (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j) →
      (liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) → CellularGenerated Q

/-- Literal unlabelled root limit, with the original unconditional
singleton criteria and the single, external BBH quotient-classification
implication. No local or global numerical orbit bound is hypothesized. -/
theorem unlabelled_limit_from_quotient_classification [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : QuotientCellularClassificationInput G) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h=>finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have none : ¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
      (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j := by
    rintro ⟨k,a,U,ψ,sort⟩
    exact finiteL (component_order_implies_liminf_top G oligo Q contains a U ψ sort)
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have cellular : CellularGenerated Q := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with f|f
    · let := f
      exact .finite Q
    · exact classification f none (qlow.trans_lt (lt_top_iff_ne_top.mpr finiteL)).ne
  let K (j : ℕ) := setAllowance G α j+1
  have bound (c) (j : ℕ) : Nonempty (ExteriorSetPalette G (cells π c) j↪Fin (K j)) := by
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite c j
    exact ⟨intrinsicPaletteEmbedding col hc⟩
  have result := partition_set_series_of_cellular G π ρ (fun _ _=>rfl) setO K (fun c j=>(bound c j).some)
    cellular r⁻¹ (inv_lt_one_of_one_lt₀ one) (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using result

/-- A structural recognition of the actual component action suffices, even if the
degree of the original action is uncountable. No arbitrary-structure classification
is invoked in this positive case. -/
theorem unlabelled_limit_of_cellular_components [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (C : CellularGenerated (finiteAgreementClosure (componentAction G ℚ).range)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) :=
  unlabelled_limit_from_quotient_classification G oligo (fun _ _ _=>C)

#print axioms unlabelled_limit_from_quotient_classification
#print axioms unlabelled_limit_of_cellular_components
end KiwiLean.R418
