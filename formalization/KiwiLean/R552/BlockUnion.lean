import KiwiLean.R552.CompleteBipartite
import KiwiLean.R552.DisjointSum
import KiwiLean.R549.Rigidity
import Mathlib.Logic.Equiv.Option

/-! # The literal disjoint union of balanced complete bipartite components

The positive-regular structural certificate is matched to the actual
indexed block graph; in particular a block union attains every coefficient
of the reference polynomial, not just its evaluations.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V W ι : Type*}

def sameIndex (I : Type*) (B : SimpleGraph W) : SimpleGraph (I × W) where
  Adj x y := x.1 = y.1 ∧ B.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := B.irrefl h.2

def blockGraph (q d : ℕ) : SimpleGraph (Fin q × (Fin d ⊕ Fin d)) :=
  sameIndex (Fin q) (completeBipartiteGraph (Fin d) (Fin d))

instance (q d : ℕ) : DecidableRel (blockGraph q d).Adj :=
  Classical.decRel _

private def reindex (e : V ≃ W) (B : SimpleGraph ι) :
    sameIndex V B ≃g sameIndex W B where
  toEquiv := e.prodCongr (Equiv.refl ι)
  map_rel_iff' := by
    intro x y
    change (e x.1 = e y.1 ∧ B.Adj x.2 y.2) ↔ _
    exact and_congr e.injective.eq_iff Iff.rfl

private def finSum (q : ℕ) : Fin (q+1) ≃ PUnit.{1} ⊕ Fin q :=
  (finSuccEquiv q).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _))

@[simp] private theorem finSum_zero (q : ℕ) : finSum q 0 = Sum.inl PUnit.unit := rfl
@[simp] private theorem finSum_succ {q : ℕ} (i : Fin q) : finSum q i.succ = Sum.inr i := by
  simp [finSum,Equiv.optionEquivSumPUnit]

private def blockSum (q d : ℕ) : blockGraph (q+1) d ≃g
    completeBipartiteGraph (Fin d) (Fin d) ⊕g blockGraph q d where
  toEquiv :=
    ((finSum q).prodCongr (Equiv.refl _)).trans <|
      (Equiv.sumProdDistrib _ _ _).trans ((Equiv.punitProd _).sumCongr (Equiv.refl _))
  map_rel_iff' := by
    have hn (i : Fin q) : (0 : Fin (q+1)) ≠ i.succ := fun e => Fin.succ_ne_zero _ e.symm
    rintro ⟨i,u⟩ ⟨j,v⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [blockGraph,sameIndex,Equiv.sumProdDistrib, Equiv.punitProd,
        Equiv.prodCongr_apply,Equiv.sumCongr_apply,hn]

@[simp] theorem matchingPolynomial_blockGraph (q d : ℕ) :
    matchingPolynomial (blockGraph q d) = blockPolynomial d ^ q := by
  induction q with
  | zero =>
    simp [matchingPolynomial,blockGraph,Polynomial.monomial_zero_left]
  | succ q ih =>
    rw [matchingPolynomial_iso (blockSum q d),matchingPolynomial_sum,
      matchingPolynomial_completeBlock,ih,pow_succ']

@[simp] theorem matchingCount_blockGraph (q d k : ℕ) :
    matchingCount (blockGraph q d) k = (blockPolynomial d ^ q).coeff k := by
  rw [← matchingPolynomial_blockGraph,coeff_matchingPolynomial]

theorem blockGraph_regular (q d : ℕ) : (blockGraph q d).IsRegularOfDegree d := by
  classical
  intro ⟨j,x⟩
  have inL (a : Fin d) : (blockGraph q d).neighborFinset (j,Sum.inl a) =
      (univ : Finset (Fin d)).map ⟨fun b => (j,Sum.inr b), fun _ _ h =>
        Sum.inr.inj (congrArg Prod.snd h)⟩ := by
    ext ⟨i,y⟩
    rw [SimpleGraph.mem_neighborFinset]
    rcases y with b | b
    · simp [blockGraph,sameIndex,completeBipartiteGraph_adj]
      change ∀ x : Fin d, ((j,Sum.inr x) : Fin q × (Fin d ⊕ Fin d)) ≠ (i,Sum.inl b)
      simp
    · simp [blockGraph,sameIndex,completeBipartiteGraph_adj]
      change j = i ↔ ∃ x : Fin d, ((j,Sum.inr x) : Fin q × (Fin d ⊕ Fin d)) = (i,Sum.inr b)
      simp
  have inR (a : Fin d) : (blockGraph q d).neighborFinset (j,Sum.inr a) =
      (univ : Finset (Fin d)).map ⟨fun b => (j,Sum.inl b), fun _ _ h =>
        Sum.inl.inj (congrArg Prod.snd h)⟩ := by
    ext ⟨i,y⟩
    rw [SimpleGraph.mem_neighborFinset]
    rcases y with b | b
    · simp [blockGraph,sameIndex,completeBipartiteGraph_adj]
      change j = i ↔ ∃ x : Fin d, ((j,Sum.inl x) : Fin q × (Fin d ⊕ Fin d)) = (i,Sum.inl b)
      simp
    · simp [blockGraph,sameIndex,completeBipartiteGraph_adj]
      change ∀ x : Fin d, ((j,Sum.inl x) : Fin q × (Fin d ⊕ Fin d)) ≠ (i,Sum.inr b)
      simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases x with a | a
  · rw [inL]
    simp
  · rw [inR]
    simp

abbrev IsBlockUnion (G : SimpleGraph V) (q d : ℕ) : Prop :=
  Nonempty (G ≃g blockGraph q d)

variable [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem component_support (v : V) :
    (G.connectedComponentMk v).supp = {z | G.Reachable v z} := by
  ext w
  simp [reachable_comm]

private def componentUnion (G : SimpleGraph V) (B : SimpleGraph W)
    (e : ∀ c : G.ConnectedComponent, G.induce c.supp ≃g B) :
    G ≃g sameIndex G.ConnectedComponent B := by
  let f (v : V) : G.ConnectedComponent × W :=
    ⟨G.connectedComponentMk v, e _ ⟨v,rfl⟩⟩
  have h (c : G.ConnectedComponent) (v : V) (hv : v ∈ c.supp) :
      f v = (c,e c ⟨v,hv⟩) := by
    have hc : G.connectedComponentMk v = c := hv
    subst c
    rfl
  have inj : Function.Injective f := by
    intro u v he
    have hv : v ∈ (G.connectedComponentMk u).supp := (congrArg Prod.fst he).symm
    rw [h _ v hv] at he
    have hu := (e (G.connectedComponentMk u)).injective (congrArg Prod.snd he)
    exact congrArg Subtype.val hu
  have sur : Function.Surjective f := by
    intro ⟨c,w⟩
    let x := (e c).symm w
    exact ⟨x.1,(h c x.1 x.2).trans (congrArg (Prod.mk c) ((e c).apply_symm_apply w))⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,?_⟩
  intro u v
  change (sameIndex G.ConnectedComponent B).Adj (f u) (f v) ↔ G.Adj u v
  by_cases hc : G.connectedComponentMk u = G.connectedComponentMk v
  · rw [h _ v hc.symm]
    change (_ = _ ∧ B.Adj (e (G.connectedComponentMk u) ⟨u,rfl⟩) (e _ ⟨v,hc.symm⟩)) ↔ _
    exact (and_iff_right (Eq.refl _)).trans ((e (G.connectedComponentMk u)).map_adj_iff)
  · exact iff_of_false (fun h => hc h.1) (fun h => hc (ConnectedComponent.connectedComponentMk_eq_of_adj h))

/-- The order identity fixes the exact number of components. -/
theorem isBlockUnion_of_balancedBlocks [DecidableRel G.Adj] {q d : ℕ}
    (hd : 0 < d) (hn : Fintype.card V = 2 * q * d)
    (hB : KiwiLean.R549.BalancedBipartiteBlocks G d) : IsBlockUnion G q d := by
  classical
  let B := completeBipartiteGraph (Fin d) (Fin d)
  have he (c : G.ConnectedComponent) : Nonempty (G.induce c.supp ≃g B) := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      rw [component_support]
      exact KiwiLean.R549.everyComponentIso_of_balancedBlocks hd hB v
  let e := componentUnion G B (fun c => (he c).some)
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,hn] at hcard
  have eq : Fintype.card G.ConnectedComponent = q := by
    apply Nat.eq_of_mul_eq_mul_right hd
    have h := hcard.symm
    rw [← two_mul, mul_left_comm, Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  exact ⟨e.trans (reindex (Fintype.equivFinOfCardEq eq) B)⟩

omit [Fintype V] in
theorem matchingCount_of_blockUnion {q d : ℕ} (h : IsBlockUnion G q d) (k : ℕ) :
    matchingCount G k = (blockPolynomial d ^ q).coeff k := by
  rw [matchingCount_iso h.some,matchingCount_blockGraph]

end KiwiLean.R552
