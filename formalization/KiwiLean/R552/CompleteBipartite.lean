import KiwiLean.R552.Matching
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! # Counting the matchings in a complete bipartite graph

An ordered matching in the literal complete bipartite graph is a pair
of injective lists of its sides. Ordering a finite matching introduces
the same factorial multiplicity for every matching.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V A B : Type*}

abbrev OrderedMatching (G : SimpleGraph V) (k : ℕ) :=
  {e : Fin k ↪ Sym2 V // IsMatching G (univ.map e)}

private def enumerates {G : SimpleGraph V} {k : ℕ} (e : OrderedMatching G k) :
    Fin k ≃ (↑(univ.map e.1) : Type _) :=
  Equiv.ofBijective (fun i => ⟨e.1 i,Finset.mem_map_of_mem e.1 (mem_univ i)⟩)
    ⟨fun _ _ h => e.1.injective (congrArg Subtype.val h),fun j => by
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp j.property
      exact ⟨i,Subtype.ext he⟩⟩

private def orderedEquiv (G : SimpleGraph V) (k : ℕ) :
    OrderedMatching G k ≃ Σ M : SizedMatching G k, Fin k ≃ (↑M.1 : Type _) where
  toFun e := ⟨⟨univ.map e.1,e.2,by simp⟩,enumerates e⟩
  invFun M := ⟨M.2.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩,by
    convert M.1.2.1 using 1
    ext x
    simp only [Finset.mem_map,mem_univ,true_and,Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (M.2 i).2,fun hx => ⟨M.2.symm ⟨x,hx⟩,by simp⟩⟩⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv M := by
    obtain ⟨M,e⟩ := M
    have hm : univ.map (e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩) = M.1 := by
      ext x
      simp only [Finset.mem_map,mem_univ,true_and,Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).2,fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩⟩
    apply Sigma.ext (Subtype.ext hm)
    have aux (M N : SizedMatching G k) (hm : M = N)
        (e : Fin k ≃ (↑M.val : Type _)) (f : Fin k ≃ (↑N.val : Type _))
        (he : ∀ i, (e i).val = (f i).val) : HEq e f := by
      subst N
      exact heq_of_eq (Equiv.ext fun i => Subtype.ext (he i))
    exact aux _ _ (Subtype.ext hm) _ _ (fun _ => rfl)

theorem card_ordered [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Nat.card (OrderedMatching G k) = matchingCount G k * k.factorial := by
  classical
  let : Fintype (OrderedMatching G k) := Fintype.ofFinite _
  rw [Nat.card_congr (orderedEquiv G k), Nat.card_eq_fintype_card, Fintype.card_sigma,
    matchingCount_eq_card]
  have h (M : SizedMatching G k) : Fintype.card (Fin k ≃ (↑M.1 : Type _)) = k.factorial := by
    have he : Fintype.card (Fin k) = Fintype.card (↑M.1 : Type _) := by
      simpa using M.2.2.symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq he),Fintype.card_fin]
  simp [h]

/-- Orient a cross edge from its left endpoint to its right endpoint. -/
def bipEdge (A B : Type*) : (A × B) ↪ Sym2 (A ⊕ B) where
  toFun i := s(Sum.inl i.1,Sum.inr i.2)
  inj' := by
    intro x y he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
    · nomatch h.1

@[simp] theorem bipEdge_mem (p : A × B) :
    bipEdge A B p ∈ (completeBipartiteGraph A B).edgeSet := by
  change s(Sum.inl p.1,Sum.inr p.2) ∈ (completeBipartiteGraph A B).edgeSet
  simp [completeBipartiteGraph_adj]

theorem exists_bipEdge {e : Sym2 (A ⊕ B)} (he : e ∈ (completeBipartiteGraph A B).edgeSet) :
    ∃ p, bipEdge A B p = e := by
  rcases e with ⟨a,b⟩
  rcases a with a | a <;> rcases b with b | b
  · simp [completeBipartiteGraph_adj] at he
  · exact ⟨(a,b),rfl⟩
  · exact ⟨(b,a),Sym2.eq_swap⟩
  · simp [completeBipartiteGraph_adj] at he

@[simp] theorem inl_mem_bipEdge {a : A} {p : A × B} :
    (Sum.inl a : A ⊕ B) ∈ bipEdge A B p ↔ a = p.1 := by
  change Sum.inl a ∈ s(Sum.inl p.1,Sum.inr p.2) ↔ _
  simp [Sym2.mem_iff]

@[simp] theorem inr_mem_bipEdge {b : B} {p : A × B} :
    (Sum.inr b : A ⊕ B) ∈ bipEdge A B p ↔ b = p.2 := by
  change Sum.inr b ∈ s(Sum.inl p.1,Sum.inr p.2) ↔ _
  simp [Sym2.mem_iff]

private def orderPairs (k : ℕ) (u : (Fin k ↪ A) × (Fin k ↪ B)) :
    OrderedMatching (completeBipartiteGraph A B) k := by
  let f : Fin k ↪ Sym2 (A ⊕ B) := ⟨fun i => bipEdge A B (u.1 i,u.2 i),
    fun _ _ h => u.1.injective (congrArg Prod.fst ((bipEdge A B).injective h))⟩
  refine ⟨f,fun e he => ?_,fun {e} he {g} hg hn {v} hv hw => ?_⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact bipEdge_mem _
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hg
    apply hn
    congr 1
    rcases v with a | b
    · exact u.1.injective ((inl_mem_bipEdge.mp hv).symm.trans (inl_mem_bipEdge.mp hw))
    · exact u.2.injective ((inr_mem_bipEdge.mp hv).symm.trans (inr_mem_bipEdge.mp hw))

private def edgePair {k : ℕ} (u : OrderedMatching (completeBipartiteGraph A B) k) (i : Fin k) :
    A × B := (exists_bipEdge (u.2.1 _ (Finset.mem_map_of_mem u.1 (mem_univ i)))).choose

private theorem edgePair_eq {k : ℕ} (u : OrderedMatching (completeBipartiteGraph A B) k) (i : Fin k) :
    bipEdge A B (edgePair u i) = u.1 i :=
  (exists_bipEdge (u.2.1 _ (Finset.mem_map_of_mem u.1 (mem_univ i)))).choose_spec

private def readPairs {k : ℕ} (u : OrderedMatching (completeBipartiteGraph A B) k) :
    (Fin k ↪ A) × (Fin k ↪ B) := by
  have h {i j : Fin k} {v : A ⊕ B} (hi : v ∈ bipEdge A B (edgePair u i))
      (hj : v ∈ bipEdge A B (edgePair u j)) : i = j := by
    rw [edgePair_eq] at hi hj
    exact u.1.injective (u.2.eq_of_incident
      (Finset.mem_map_of_mem u.1 (mem_univ i)) (Finset.mem_map_of_mem u.1 (mem_univ j)) hi hj)
  exact ⟨⟨fun i => (edgePair u i).1,fun i j he =>
       h (v := Sum.inl (edgePair u i).1) (inl_mem_bipEdge.mpr rfl) (inl_mem_bipEdge.mpr he)⟩,
    ⟨fun i => (edgePair u i).2,fun i j he =>
       h (v := Sum.inr (edgePair u i).2) (inr_mem_bipEdge.mpr rfl) (inr_mem_bipEdge.mpr he)⟩⟩

/-- Two ordered sides give exactly the ordered matchings of the complete
bipartite graph, with no bipartiteness or Hall theorem hypotheses. -/
def orderedBipartiteEquiv (A B : Type*) (k : ℕ) :
    ((Fin k ↪ A) × (Fin k ↪ B)) ≃ OrderedMatching (completeBipartiteGraph A B) k where
  toFun := orderPairs k
  invFun := readPairs
  left_inv u := by
    have h (i : Fin k) : edgePair (orderPairs k u) i = (u.1 i,u.2 i) :=
      (bipEdge A B).injective (edgePair_eq _ _)
    apply Prod.ext <;> apply Function.Embedding.ext <;> intro i
    · exact congrArg Prod.fst (h i)
    · exact congrArg Prod.snd (h i)
  right_inv u := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact edgePair_eq _ _

/-- Rectangular (K_{a,b}), used also after arbitrary endpoint deletions. -/
theorem matchingCount_completeBipartite [Fintype A] [Fintype B] (k : ℕ) :
    matchingCount (completeBipartiteGraph A B) k =
      (Fintype.card A).choose k * (Fintype.card B).choose k * k.factorial := by
  classical
  have he := Nat.card_congr (orderedBipartiteEquiv A B k)
  rw [card_ordered,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_embedding_eq,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  rw [← he]
  ring

@[simp] theorem matchingPolynomial_completeBlock (d : ℕ) :
    matchingPolynomial (completeBipartiteGraph (Fin d) (Fin d)) = blockPolynomial d := by
  ext k
  simp [matchingCount_completeBipartite,pow_two]

end KiwiLean.R552
