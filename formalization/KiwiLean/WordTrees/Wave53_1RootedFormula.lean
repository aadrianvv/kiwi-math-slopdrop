import KiwiLean.WordTrees.Wave53_1RootSum

namespace KiwiLean.Wave53_1
open scoped BigOperators
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

def rootAnchor {S : Finset X} {x : X} (h : x∉S) : Option S ↪ X where
  toFun := fun a => a.elim x Subtype.val
  inj' := by
    intro a b he
    cases a <;> cases b
    · rfl
    · rename_i b
      change x=b.val at he
      exact (h (he.symm ▸ b.property)).elim
    · rename_i a
      change a.val=x at he
      exact (h (he ▸ a.property)).elim
    · exact congrArg some (Subtype.ext he)

def rootTarget (u : AllEquipped X) : Option u.1 → Option u.1 := Option.map u.2

omit [Fintype X] in
theorem rootAnchor_matches {x : X} {u : AllEquipped X} (h : x∉u.1) (F : X → X) :
    (F x=x ∧ Matches F u) ↔
      ∀ i, F (rootAnchor h i)=rootAnchor h (rootTarget u i) := by
  constructor
  · rintro ⟨h₀,hS⟩ (_|i)
    · exact h₀
    · exact hS i
  · intro q
    exact ⟨q none,fun i => q (some i)⟩

noncomputable def partitionTerms {A : Type*} [Fintype A] (_a : A ↪ X) (τ : A → A)
    (w : List Bool) : ℕ := by
  classical
  let _ : Fintype (ValidPartition A w τ) := Fintype.ofFinite _
  exact ∑ p : ValidPartition A w τ,
    (Fintype.card X-Fintype.card A).descFactorial (Nat.card p.Blocks-Fintype.card A) *
      (Fintype.card X)^(2*Fintype.card X-Nat.card (Set.range p.key))

omit [DecidableEq X] in
theorem partitionTerms_eq {A : Type*} [Fintype A] (a : A ↪ X) (τ : A → A) (w : List Bool) :
    Nat.card {B : Automaton X // ∀ i, follow B w (a i)=a (τ i)}=partitionTerms a τ w :=
  anchored_partition_sum a τ w

noncomputable def rootEndpointCount (w : List Bool) (x : X) (u : AllEquipped X) : ℕ :=
  if h : x∉u.1 then partitionTerms (rootAnchor h) (rootTarget u) w else 0

theorem rootEndpointCount_eq (w : List Bool) (x : X) (u : AllEquipped X) :
    (Finset.univ.filter fun B : Automaton X =>
      follow B w x=x ∧ x∉u.1 ∧ Matches (follow B w) u).card=rootEndpointCount w x u := by
  classical
  by_cases h : x∉u.1
  · rw [rootEndpointCount,dite_eq_left h,←partitionTerms_eq]
    let s := (Finset.univ.filter fun B : Automaton X => follow B w x=x ∧ x∉u.1 ∧ Matches (follow B w) u)
    change s.card=_
    rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun B => ?_)
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,h,not_false_eq_true]
    exact rootAnchor_matches h _
  · simp [rootEndpointCount,h]

theorem rooted_partition_formula (w : List Bool) (x : X) :
    ((Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x}).card : ℤ) =
      ∑ u : AllEquipped X, signWeight u * (rootEndpointCount w x u : ℤ) := by
  rw [rooted_count_endpoint]
  exact Finset.sum_congr rfl fun u _ => by rw [rootEndpointCount_eq]

#print axioms rooted_partition_formula
end KiwiLean.Wave53_1
