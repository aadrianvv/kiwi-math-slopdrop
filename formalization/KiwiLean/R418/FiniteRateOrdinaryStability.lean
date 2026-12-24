import KiwiLean.R418.FiniteParameterDeletion
import KiwiLean.R418.TupleUnaryCut
import KiwiLean.R418.QuotientTrichotomy

/-! Ordinary (arbitrary tuple/tuple) stability for the genuine finite-rate component
quotient, proved from its real orbit geometry. No unary reduction theorem, stability
classification, or hypothesis about indiscernible sequences is assumed. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α β : Type*}

/-- The deletion rule, and hence arbitrary tuple/tuple stability, follows from
finite lower labelled growth as soon as unary order tables are excluded. -/
theorem finite_rate_no_invariant_tuple_order (G : Subgroup (Equiv.Perm β))
    (oligo : ∀n,Finite (TupleOrbits G β n)) (finite : liminf (rootRate (tupleOrbitSeq G β)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    {k w : ℕ} (R : (Fin k→β)→(Fin w→β)→Prop)
    (inv : ∀(g:G) a b, R (g.val ∘ a) (g.val ∘ b) ↔ R a b) : ¬TupleHalfGraphTables R := by
  classical
  intro half
  let : Infinite β := tuple_halfgraphs_force_infinite half
  apply no_tuple_order_of_one_point_deletion G oligo _ R inv half
  intro ι _ _ _ _ D w I ind y
  exact tuple_row_one_exception_of_no_unary G oligo finite noH D I ind y

/-- A canonical first-order formula of any two tuple widths is genuinely group-invariant. -/
theorem finite_rate_no_tuple_order (G : Subgroup (Equiv.Perm β))
    (oligo : ∀n,Finite (TupleOrbits G β n)) (finite : liminf (rootRate (tupleOrbitSeq G β)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    {k w : ℕ} (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→β) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  apply finite_rate_no_invariant_tuple_order G oligo finite noH
  intro g a b
  let v := Sum.elim (Fin.elim0 : Fin 0→β) (Sum.elim a b)
  have e : (actionLanguageEquiv G g) ∘ v=Sum.elim Fin.elim0 (Sum.elim (g.val∘a) (g.val∘b)) := by
    funext j; rcases j with t|t|t; exact Fin.elim0 t; rfl; rfl
  have h := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) ψ (v:=v)
  rw [e] at h; exact h

/-- The quotient of the genuine component partition has no ordinary arbitrary-arity
order property. Its domain need not itself be infinite or countable. -/
theorem component_finite_rate_no_tuple_order [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q)
    (finite : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤)
    {k w : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→GenuineComponents G ℚ) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  have qfin (n) : Finite (TupleOrbits Q (GenuineComponents G ℚ) n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  exact finite_rate_no_tuple_order Q qfin finite (component_finite_rate_forbids_patterns G oligo Q cover finite).1 ψ

/-- It already suffices that the *original action* has finite normalized lower growth. -/
theorem original_finite_rate_no_component_tuple_order [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q) (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    {k w : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→GenuineComponents G ℚ) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q cover n
  exact component_finite_rate_no_tuple_order G oligo Q cover (qlow.trans_lt (lt_top_iff_ne_top.mpr finite)).ne ψ

#print axioms finite_rate_no_invariant_tuple_order
#print axioms component_finite_rate_no_tuple_order
#print axioms original_finite_rate_no_component_tuple_order
end KiwiLean.R418
