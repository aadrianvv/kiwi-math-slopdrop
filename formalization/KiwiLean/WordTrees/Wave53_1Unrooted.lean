import KiwiLean.WordTrees.Wave53_1RootedFormula

namespace KiwiLean.Wave53_1
open scoped BigOperators
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

def conjugate (σ : Equiv.Perm X) : Automaton X ≃ Automaton X where
  toFun A b x := σ (A b (σ.symm x))
  invFun A b x := σ.symm (A b (σ x))
  left_inv A := by funext b x; simp
  right_inv A := by funext b x; simp

omit [DecidableEq X] [Fintype X] in
theorem conjugate_periodic (σ : Equiv.Perm X) (A : Automaton X) (w : List Bool) (x : X) :
    σ x∈periodicPts (follow (conjugate σ A) w) ↔ x∈periodicPts (follow A w) := by
  have h : Semiconj σ (follow A w) (follow (conjugate σ A) w) :=
    fun x' => (follow_relabel σ A w x').symm
  have h' : Semiconj σ.symm (follow (conjugate σ A) w) (follow A w) :=
    fun y => by
      have eq := congrArg σ.symm (h (σ.symm y))
      simpa using eq.symm
  exact ⟨fun hx => by simpa using h'.mapsTo_periodicPts hx,fun hx => h.mapsTo_periodicPts hx⟩

omit [DecidableEq X] [Fintype X] in
theorem conjugate_root (σ : Equiv.Perm X) (A : Automaton X) (w : List Bool) (x : X) :
    periodicPts (follow (conjugate σ A) w)={σ x} ↔ periodicPts (follow A w)={x} := by
  constructor
  · intro h
    ext y
    rw [←conjugate_periodic σ A w y,h]
    exact σ.injective.eq_iff
  · intro h
    ext y
    obtain ⟨z,rfl⟩ := σ.surjective y
    rw [conjugate_periodic,h]
    exact σ.injective.eq_iff.symm

theorem rooted_uniform (w : List Bool) (x y : X) :
    (Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x}).card =
    (Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={y}).card := by
  classical
  let σ := Equiv.swap x y
  let ψ := conjugate σ
  let s := (Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x})
  let t := (Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={y})
  change s.card=t.card
  have he : s.map ψ.toEmbedding=t := by
    ext B
    obtain ⟨A,rfl⟩ := ψ.surjective B
    change ψ.toEmbedding A ∈ s.map ψ.toEmbedding ↔ ψ A∈t
    rw [Finset.mem_map' ψ.toEmbedding]
    simp only [s,t,Finset.mem_filter,Finset.mem_univ,true_and]
    have h := conjugate_root σ A w x
    change periodicPts (follow (ψ A) w)={σ x} ↔ _ at h
    rw [show σ x=y from Equiv.swap_apply_left _ _] at h
    exact h.symm
  rw [←he,Finset.card_map]

abbrev IsWordTree (w : List Bool) (B : Automaton X) : Prop :=
  ∃ x : X, periodicPts (follow B w)={x}

theorem sum_root_counts (w : List Bool) :
    ((Finset.univ.filter fun B : Automaton X => IsWordTree w B).card : ℤ) =
      ∑ x : X, ((Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x}).card : ℤ) := by
  classical
  have sumCard (s : Finset (Automaton X)) : (s.card : ℤ) = ∑ _B∈s, (1:ℤ) := by simp
  simp_rw [sumCard,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : IsWordTree w B
  · obtain ⟨x,hx⟩ := h
    have hw : IsWordTree w B := ⟨x,hx⟩
    simp only [hx,Set.singleton_eq_singleton_iff,ite_eq_left hw]
    simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun e => h ⟨x,e⟩)

noncomputable def rootCount (w : List Bool) (x : X) : ℤ :=
  ((Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x}).card : ℤ)

noncomputable def treeCount (w : List Bool) : ℤ :=
  ((Finset.univ.filter fun B : Automaton X => IsWordTree w B).card : ℤ)

theorem treeCount_eq_sum (w : List Bool) :
    treeCount (X:=X) w=∑ x : X, rootCount w x :=
  sum_root_counts w

theorem rootCount_eq_sum (w : List Bool) (x : X) :
    rootCount w x=∑ u : AllEquipped X, signWeight u*(rootEndpointCount w x u : ℤ) :=
  rooted_partition_formula w x

theorem rootCount_uniform (w : List Bool) (x y : X) : rootCount w x=rootCount w y :=
  congrArg (fun k : ℕ => (k : ℤ)) (rooted_uniform w x y)

theorem wordTree_partition_formula (w : List Bool) (x : X) :
    treeCount (X:=X) w=(Fintype.card X : ℤ)*∑ u : AllEquipped X, signWeight u*(rootEndpointCount w x u : ℤ) := by
  rw [treeCount_eq_sum,←rootCount_eq_sum]
  have he : (∑ y : X, rootCount w y) = ∑ _y : X, rootCount w x :=
    Finset.sum_congr rfl (fun y _ => rootCount_uniform w y x)
  rw [he]
  simp

#print axioms wordTree_partition_formula
end KiwiLean.Wave53_1
