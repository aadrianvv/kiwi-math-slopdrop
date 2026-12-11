import KiwiLean.WordTrees.Wave53_1Unrooted
import KiwiLean.WordTrees.Wave53_1Joint

namespace KiwiLean.Wave53_1
open scoped BigOperators
open Function
variable {A B X : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
  [DecidableEq X] [Fintype X]

omit [DecidableEq A] [DecidableEq B] in
theorem sizes_equiv (e : A ≃ B) {f : A → A} {g : B → B}
    (h : Semiconj e f g) : cycleSizes f=cycleSizes g := by
  classical
  have he := cycles_map_range e.toEmbedding h
  have hf : (cycles g).filter (fun C => ∀ x∈C, x∈Set.range e.toEmbedding)=cycles g := by
    apply Finset.filter_true_of_mem
    intro C _ x _
    exact e.surjective x
  have hc := congrArg (fun s : Finset (Finset B) => s.val.map Finset.card) (he.trans hf)
  rw [cycleSizes,cycleSizes,←hc,Finset.map_val,Multiset.map_map]
  congr 1
  funext D
  exact (Finset.card_map e.toEmbedding).symm

theorem similar_of_sizes (σ : Equiv.Perm A) (τ : Equiv.Perm B) (h : cycleSizes σ=cycleSizes τ) :
    ∃ e : A ≃ B, Semiconj e σ τ := by
  have hsz : Fintype.card A=Fintype.card B := by
    have he := congrArg Multiset.sum h
    rw [cycleSizes_perm,cycleSizes_perm,σ.partition.parts_sum,τ.partition.parts_sum] at he
    exact he
  let e := Fintype.equivOfCardEq hsz
  let υ := e.permCongr σ
  have h0 : Semiconj e σ υ := fun a => by simp [υ]
  have hu : cycleSizes υ=cycleSizes τ := (sizes_equiv e h0).symm.trans h
  rw [cycleSizes_perm,cycleSizes_perm] at hu
  have ht := congrArg (Multiset.filter (fun n => 2≤n)) hu
  rw [Equiv.Perm.filter_parts_partition_eq_cycleType,
    Equiv.Perm.filter_parts_partition_eq_cycleType] at ht
  obtain ⟨π,hπ⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr ht)
  have hπ' : Semiconj π υ τ := by
    intro b
    have he := congrArg (fun s : Equiv.Perm B => s (π b)) hπ
    simpa [Equiv.Perm.mul_apply] using he
  exact ⟨e.trans π,fun a => (congrArg π (h0 a)).trans (hπ' (e a))⟩

omit [DecidableEq A] [DecidableEq B] [DecidableEq X] in
theorem partitionTerms_congr (a : A ↪ X) (b : B ↪ X) (f : A → A) (g : B → B)
    (e : A ≃ B) (h : Semiconj e f g) (w : List Bool) :
    partitionTerms a f w=partitionTerms b g w := by
  classical
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair (fun i => a i) (fun i => b (e i))
    a.injective (b.injective.comp e.injective)
  have he (T : Automaton X) :
      (∀ i,follow T w (a i)=a (f i)) ↔
      (∀ j,follow (conjugate ρ T) w (b j)=b (g j)) := by
    constructor
    · intro hT j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [←hρ i,show g (e i)=e (f i) from (h i).symm,←hρ (f i)]
      exact (follow_relabel ρ T w (a i)).trans (congrArg ρ (hT i))
    · intro hT i
      have h' := hT (e i)
      rw [←hρ i,show g (e i)=e (f i) from (h i).symm,←hρ (f i)] at h'
      exact ρ.injective ((follow_relabel ρ T w (a i)).symm.trans h')
  rw [←partitionTerms_eq,←partitionTerms_eq]
  exact Nat.card_congr (Equiv.subtypeEquiv (conjugate ρ) he)

theorem jointTerm_same_type (w : List Bool) {u v : AllEquipped X}
    (h : cycleSizes (u.2 : u.1 → u.1)=cycleSizes (v.2 : v.1 → v.1)) :
    partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w =
      partitionTerms (Function.Embedding.subtype (·∈v.1)) v.2 w := by
  obtain ⟨e,he⟩ := similar_of_sizes u.2 v.2 h
  exact partitionTerms_congr _ _ _ _ e he w

theorem rootedTerm_same_type (w : List Bool) (x : X) {u v : AllEquipped X}
    (hu : x∉u.1) (hv : x∉v.1)
    (h : cycleSizes (u.2 : u.1 → u.1)=cycleSizes (v.2 : v.1 → v.1)) :
    rootEndpointCount w x u=rootEndpointCount w x v := by
  obtain ⟨e,he⟩ := similar_of_sizes u.2 v.2 h
  rw [rootEndpointCount,rootEndpointCount,dite_eq_left hu,dite_eq_left hv]
  exact partitionTerms_congr _ _ _ _ (Equiv.optionCongr e)
    (fun i => by cases i with | none => rfl | some i => exact congrArg some (he i)) w

#print axioms rootedTerm_same_type
#print axioms jointTerm_same_type
end KiwiLean.Wave53_1
