import KiwiLean.R552.FixedCompletions
import KiwiLean.R552.FibrePolynomial
import KiwiLean.R552.BlockUnion

/-! # The exact block-completion coefficients for arbitrary prescribed endpoints -/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

abbrev BlockVertices (q d : ℕ) := Fin q × (Fin d ⊕ Fin d)

variable {q d : ℕ}

def removedLeft (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q) : Finset (Fin d) :=
  Finset.univ.filter fun a => ((i, Sum.inl a) : BlockVertices q d) ∈ covered F

def removedRight (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q) : Finset (Fin d) :=
  Finset.univ.filter fun a => ((i, Sum.inr a) : BlockVertices q d) ∈ covered F

def removedPartsEquiv (F : Finset (Sym2 (BlockVertices q d))) :
    (↑(covered F) : Type) ≃
      Σ i : Fin q, (↑(removedLeft F i) : Type) ⊕ (↑(removedRight F i) : Type) where
  toFun
    | ⟨(i, Sum.inl a),ha⟩ => ⟨i,.inl ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩⟩
    | ⟨(i, Sum.inr a),ha⟩ => ⟨i,.inr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩⟩
  invFun
    | ⟨i,Sum.inl a⟩ => ⟨(i,Sum.inl a.1),(Finset.mem_filter.mp a.2).2⟩
    | ⟨i,Sum.inr a⟩ => ⟨(i,Sum.inr a.1),(Finset.mem_filter.mp a.2).2⟩
  left_inv := by rintro ⟨⟨i, a | a⟩,ha⟩ <;> rfl
  right_inv := by rintro ⟨i,a | a⟩ <;> rfl

theorem removed_card (F : Finset (Sym2 (BlockVertices q d))) :
    (∑ i, ((removedLeft F i).card + (removedRight F i).card)) = (covered F).card := by
  have he := Fintype.card_congr (removedPartsEquiv F)
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_sum] using he.symm

private def aliveLeft (U : Set (BlockVertices q d)) (i : Fin q) : Set (Fin d) :=
  {a | (i,Sum.inl a) ∈ U}

private def aliveRight (U : Set (BlockVertices q d)) (i : Fin q) : Set (Fin d) :=
  {a | (i,Sum.inr a) ∈ U}

private def blockIndex (U : Set (BlockVertices q d)) (v : U) : Fin q := v.1.1

private def cellMap (U : Set (BlockVertices q d)) (i : Fin q) :
    (aliveLeft U i ⊕ aliveRight U i) → {v : U // blockIndex U v = i}
  | .inl a => ⟨⟨(i,Sum.inl a.1),a.2⟩,rfl⟩
  | .inr a => ⟨⟨(i,Sum.inr a.1),a.2⟩,rfl⟩

private lemma cellMap_inj (U : Set (BlockVertices q d)) (i : Fin q) :
    Function.Injective (cellMap U i) := by
  rintro (a | a) (b | b) he <;> apply_fun (fun p : {v : U // blockIndex U v = i} => p.1.1.2) at he
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
  · nomatch he
  · nomatch he
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))

private lemma cellMap_surj (U : Set (BlockVertices q d)) (i : Fin q) :
    Function.Surjective (cellMap U i) := by
  rintro ⟨⟨⟨j,a | a⟩,ha⟩,hj⟩
  · change j = i at hj
    subst j
    exact ⟨Sum.inl ⟨a,ha⟩,rfl⟩
  · change j = i at hj
    subst j
    exact ⟨Sum.inr ⟨a,ha⟩,rfl⟩

set_option backward.isDefEq.respectTransparency false in
private def cellIso (U : Set (BlockVertices q d)) (i : Fin q) :
    completeBipartiteGraph (aliveLeft U i) (aliveRight U i) ≃g
      ((blockGraph q d).induce U).induce {v | blockIndex U v = i} where
  toEquiv := Equiv.ofBijective (cellMap U i) ⟨cellMap_inj U i,cellMap_surj U i⟩
  map_rel_iff' := by
    intro x y
    rw [Equiv.ofBijective_apply,Equiv.ofBijective_apply,SimpleGraph.induce_adj,SimpleGraph.induce_adj]
    rcases x with a | a <;> rcases y with b | b <;>
      simp [blockGraph,sameIndex,cellMap,completeBipartiteGraph_adj]

private theorem aliveLeft_eq (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q) :
    aliveLeft (free F : Set (BlockVertices q d)) i = (((removedLeft F i)ᶜ : Finset (Fin d)) : Set (Fin d)) := by
  ext a
  change (i,Sum.inl a) ∈ free F ↔ a ∈ (removedLeft F i)ᶜ
  simp [free,removedLeft]

private theorem aliveRight_eq (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q) :
    aliveRight (free F : Set (BlockVertices q d)) i = (((removedRight F i)ᶜ : Finset (Fin d)) : Set (Fin d)) := by
  ext a
  change (i,Sum.inr a) ∈ free F ↔ a ∈ (removedRight F i)ᶜ
  simp [free,removedRight]

private theorem card_aliveLeft (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q)
    [Fintype (aliveLeft (free F : Set (BlockVertices q d)) i)] :
    Fintype.card (aliveLeft (free F : Set (BlockVertices q d)) i) = d - (removedLeft F i).card := by
  let e : aliveLeft (free F : Set (BlockVertices q d)) i ≃
      (↑((removedLeft F i)ᶜ) : Type _) := Equiv.subtypeEquivRight fun v => by
        rw [aliveLeft_eq F i]
        rfl
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

private theorem card_aliveRight (F : Finset (Sym2 (BlockVertices q d))) (i : Fin q)
    [Fintype (aliveRight (free F : Set (BlockVertices q d)) i)] :
    Fintype.card (aliveRight (free F : Set (BlockVertices q d)) i) = d - (removedRight F i).card := by
  let e : aliveRight (free F : Set (BlockVertices q d)) i ≃
      (↑((removedRight F i)ᶜ) : Type _) := Equiv.subtypeEquivRight fun v => by
        rw [aliveRight_eq F i]
        rfl
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

/-- Every surviving block is a literal rectangular complete bipartite graph. -/
theorem fixedCompletionCount_blockGraph (F : Finset (Sym2 (BlockVertices q d))) (k : ℕ) :
    fixedCompletionCount (blockGraph q d) F k =
      (∏ i : Fin q, matchingPolynomial
        (completeBipartiteGraph (Fin (d-(removedLeft F i).card))
          (Fin (d-(removedRight F i).card)))).coeff k := by
  classical
  let U : Set (BlockVertices q d) := free F
  let H := (blockGraph q d).induce U
  have hix {x y : U} (h : H.Adj x y) : blockIndex U x = blockIndex U y :=
    h.1
  have hi := matchingPolynomial_fibres q H (blockIndex U) (fun {x y} h => hix (x := x) (y := y) h)
  rw [fixedCompletionCount_eq_induced,← coeff_matchingPolynomial]
  change (matchingPolynomial H).coeff k = _
  rw [hi]
  apply congrArg (fun P : ℕ[X] => P.coeff k)
  refine Finset.prod_congr rfl fun i _ => ?_
  let : Fintype (aliveLeft U i) := Fintype.ofFinite _
  let : Fintype (aliveRight U i) := Fintype.ofFinite _
  let A := Fintype.equivFinOfCardEq (card_aliveLeft F i)
  let B := Fintype.equivFinOfCardEq (card_aliveRight F i)
  let ei := (cellIso U i).symm.trans (completeBipartiteGraphCongr A B)
  exact @matchingPolynomial_iso _ _ (Fintype.ofFinite _) _ _ _ ei

end KiwiLean.R552
