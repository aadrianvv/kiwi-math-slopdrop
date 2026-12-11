import KiwiLean.WordTrees.Wave53_1RootedFormula

namespace KiwiLean.Wave53_1
open scoped BigOperators
variable {X : Type*} [DecidableEq X] [Fintype X]
variable {R : Type*} [CommSemiring R]

noncomputable def jointWeight (z : ℕ → R) (u : AllEquipped X) : R :=
  ∏ D∈cycles (u.2 : u.1 → u.1),z D.card

theorem joint_equipped_sum (F : X → X) (z : ℕ → R) :
    (∏ D∈cycles F,(1+z D.card)) =
      (∑ u : AllEquipped X, if Matches F u then jointWeight z u else 0) := by
  classical
  rw [joint_family_expansion,←Finset.sum_filter]
  let e := cycleSelectionEquiv F
  let f := selectEquippedEquiv F
  let K := (cycles F).powerset
  let Q := (Finset.univ : Finset (AllEquipped X)).filter (Matches F)
  let lift : ∀ C∈K, CycleSelection F := fun C h => ⟨C,Finset.mem_powerset.mp h⟩
  change (∑ C∈K,∏ D∈C,z D.card) = ∑ u∈Q,jointWeight z u
  refine Finset.sum_bij (fun C h => (f (e (lift C h))).val) ?_ ?_ ?_ ?_
  · intro C h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f (e (lift C h))).property⟩
  · intro C hC D hD he
    exact congrArg Subtype.val (e.injective (f.injective (Subtype.ext he)))
  · intro u hu
    let y : {u : AllEquipped X // Matches F u} := ⟨u,(Finset.mem_filter.mp hu).2⟩
    let a := e.symm (f.symm y)
    have ha : a.val∈K := Finset.mem_powerset.mpr a.property
    refine ⟨a.val,ha,?_⟩
    change (f (e (e.symm (f.symm y)))).val = u
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · intro C hC
    have eq := cycle_selection_map F (lift C hC)
    change (cycles ((e (lift C hC)).2.val : (e (lift C hC)).1 → _)).map _ = C at eq
    conv_lhs => rw [←eq,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro D _
    exact congrArg z (Finset.card_map _)

theorem joint_endpointCount_eq (w : List Bool) (u : AllEquipped X) :
    (Finset.univ.filter fun B : Automaton X => Matches (follow B w) u).card =
      partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w := by
  classical
  rw [←partitionTerms_eq,←Fintype.card_coe,←Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun B => ?_)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- The full joint enumeration, with one factor for each cycle and with
the fibre counts evaluated by the finite equality-partition formula. -/
theorem joint_partition_formula (w : List Bool) (z : ℕ → R) :
    (∑ B : Automaton X, ∏ D∈cycles (follow B w),(1+z D.card)) =
      ∑ u : AllEquipped X,
        jointWeight z u*(partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w : R) := by
  classical
  simp_rw [joint_equipped_sum (follow _ _) z]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [←joint_endpointCount_eq w u]
  have hc (s : Finset (Automaton X)) : (s.card : R) = ∑ _B∈s,(1:R) := by simp
  rw [hc,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : Matches (follow B w) u
  · simp only [ite_eq_left h,mul_one]
  · simp only [ite_eq_right h,mul_zero]

#print axioms joint_partition_formula
end KiwiLean.Wave53_1
