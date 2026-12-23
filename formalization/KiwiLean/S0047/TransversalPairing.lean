import OAI.RepresentationTheory.Saxl.SignEquivalence
import KiwiLean.S0047.FerrersIncidence

/-! The sign-conjugate polytabloid pairing vanishes off the true transversal incidence
relation. It is an actual bilinear word-space entry, not an abstract assumed kernel. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private lemma signC_ne_zero {n} (g : Equiv.Perm (Fin n)) : signC g ≠ 0 :=
  fun hz => by have h := signC_mul_self g; rw [hz,zero_mul] at h; exact zero_ne_one h

def polytabloidVector {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) : Specht t :=
  ⟨polytabloid t,mem_cyclic _ _⟩

private lemma fixed_after_sign_intertwiner {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (σ : Representation ℂ (Equiv.Perm (Fin n)) W) (J : ρ.Equiv (signTwist σ)) (g : Equiv.Perm (Fin n))
    (x : V) (hx : ρ g x = signC g • x) : σ g (J x) = J x := by
  have H := LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g) x
  change J (ρ g x) = signC g • σ g (J x) at H
  rw [hx,map_smul] at H
  exact ((smul_right_injective W (signC_ne_zero g)) H).symm

private lemma alternate_to_fixed {n : ℕ} {μ ν : YoungDiagram} (s : Tableau n μ) (t : Tableau n ν)
    (J : (spechtRep s).Equiv (signTwist (spechtRep t))) (g : columnGroup s) :
    wordRep n _ g.val (J (polytabloidVector s)).val = (J (polytabloidVector s)).val := by
  let x := polytabloidVector s
  have E : spechtRep s g.val x = signC g.val • x := Subtype.ext (polytabloid_alternating s g)
  exact congrArg (fun z : Specht t => z.val) (fixed_after_sign_intertwiner (spechtRep s) (spechtRep t) J g.val x E)

/-- An odd relabeling lying in the two column groups forces zero exactly because the
twisted first polytabloid is fixed and the untwisted second one is negated. -/
theorem common_odd_pair_zero {n : ℕ} {μ ν : YoungDiagram} (s : Tableau n μ) (t : Tableau n ν)
    (J : (spechtRep s).Equiv (signTwist (spechtRep t))) (g : Equiv.Perm (Fin n))
    (hs : g ∈ columnGroup s) (ht : g ∈ columnGroup t) (ho : signC g = -1) :
    dotProduct (J (polytabloidVector s)).val (polytabloid t) = 0 := by
  have E := wordPair_move g (J (polytabloidVector s)).val (polytabloid t)
  have H : wordRep n _ g⁻¹ (polytabloid t) = signC g⁻¹ • polytabloid t :=
    polytabloid_alternating t ⟨g⁻¹,(columnGroup t).inv_mem ht⟩
  rw [alternate_to_fixed s t J ⟨g,hs⟩,H,dotProduct_smul,signC_inv,ho,smul_eq_mul,neg_one_mul] at E
  exact CharZero.neg_eq_self_iff.mp E.symm

private lemma swap_column {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) {i j : Fin n}
    (h : (t i).val.2 = (t j).val.2) : Equiv.swap i j ∈ columnGroup t := by
  intro k
  by_cases hi : k=i
  · subst k; simpa using h.symm
  by_cases hj : k=j
  · subst k; simpa using h
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Every nonzero sign-pairing entry has no repeated pair of column indices. -/
theorem nonzero_pair_transversal {n : ℕ} {μ ν : YoungDiagram} (s : Tableau n μ) (t : Tableau n ν)
    (J : (spechtRep s).Equiv (signTwist (spechtRep t)))
    (hn : dotProduct (J (polytabloidVector s)).val (polytabloid t) ≠ 0) :
    Function.Injective fun i => ((s i).val.2,(t i).val.2) := by
  intro i j e
  by_contra hij
  apply hn
  change ((s i).val.2,(t i).val.2) = ((s j).val.2,(t j).val.2) at e
  have E := Prod.mk.inj e
  apply common_odd_pair_zero s t J (Equiv.swap i j)
    (swap_column s (i:=i) (j:=j) E.1) (swap_column t (i:=i) (j:=j) E.2)
  simp [signC_def,Equiv.Perm.sign_swap hij]

#print axioms nonzero_pair_transversal
end
end KiwiLean.S0047
