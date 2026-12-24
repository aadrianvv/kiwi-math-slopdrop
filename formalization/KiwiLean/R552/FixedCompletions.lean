import KiwiLean.R552.FreeGraph
import Mathlib.Data.Finset.Preimage

/-! # The finite matching count after removing prescribed endpoints

Induced matchings are exactly the ambient edge families supported on
the chosen vertex set. In particular a prescribed edge does not have
to belong to the graph used to complete the matching.
-/

set_option autoImplicit false
open Set Finset
noncomputable section
namespace KiwiLean.R552

variable {V : Type*}

private def valEdge (U : Set V) : Sym2 U ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val,Sym2.map.injective Subtype.val_injective⟩

private lemma valEdge_adj {G : SimpleGraph V} {U : Set V} {e : Sym2 U} :
    valEdge U e ∈ G.edgeSet ↔ e ∈ (G.induce U).edgeSet := by
  rcases e with ⟨a,b⟩
  rfl

private theorem matching_map_valEdge {G : SimpleGraph V} {U : Set V}
    {M : Finset (Sym2 U)} : IsMatching G (M.map (valEdge U)) ↔ IsMatching (G.induce U) M := by
  constructor
  · intro hm
    refine ⟨fun e he => valEdge_adj.mp (hm.1 _ (Finset.mem_map_of_mem _ he)),?_⟩
    intro e he f hf hn v hve hvf
    exact hm.2 (Finset.mem_map_of_mem _ he) (Finset.mem_map_of_mem _ hf)
      (fun hh => hn ((valEdge U).injective hh))
      (Sym2.mem_map.mpr ⟨v,hve,rfl⟩) (Sym2.mem_map.mpr ⟨v,hvf,rfl⟩)
  · intro hm
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact valEdge_adj.mpr (hm.1 a ha)
    · intro e he f hf hn v hve hvf
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨u,hu,huv⟩ := Sym2.mem_map.mp hve
      obtain ⟨w,hw,hwv⟩ := Sym2.mem_map.mp hvf
      have heq : u = w := Subtype.ext (huv.trans hwv.symm)
      exact hm.2 ha hb (fun e => hn (congrArg (valEdge U) e)) hu (heq.symm ▸ hw)

private theorem edge_range_of_mem {U : Set V} {e : Sym2 V} (he : ∀ v ∈ e, v ∈ U) :
    e ∈ Set.range (valEdge U) := by
  rcases e with ⟨a,b⟩
  exact ⟨s(⟨a,he _ (Sym2.mem_iff.mpr (Or.inl rfl))⟩,
      ⟨b,he _ (Sym2.mem_iff.mpr (Or.inr rfl))⟩),rfl⟩

/-- Literal ambient edge sets with all endpoints in U. -/
def inducedMatchingEquiv (G : SimpleGraph V) (U : Set V) (k : ℕ) :
    SizedMatching (G.induce U) k ≃
      {M : SizedMatching G k // ∀ e ∈ M.1, ∀ v ∈ e, v ∈ U} := by
  classical
  let f (M : SizedMatching (G.induce U) k) :
      {M : SizedMatching G k // ∀ e ∈ M.1, ∀ v ∈ e, v ∈ U} :=
    ⟨⟨M.1.map (valEdge U), matching_map_valEdge.mpr M.2.1, (Finset.card_map _).trans M.2.2⟩,
      by
        intro e he v hv
        obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp he
        obtain ⟨x,_,rfl⟩ := Sym2.mem_map.mp hv
        exact x.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro M N eq
    apply Subtype.ext
    have h := congrArg (fun z : {M : SizedMatching G k // ∀ e ∈ M.1, ∀ v ∈ e, v ∈ U} =>
      z.1.1) eq
    exact Finset.map_injective (f := valEdge U) h
  · intro M
    let N := M.1.1.preimage (valEdge U) (valEdge U).injective.injOn
    have he : N.map (valEdge U) = M.1.1 := by
      ext e
      constructor
      · intro he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
        exact Finset.mem_preimage.mp ha
      · intro he
        obtain ⟨e,rfl⟩ := edge_range_of_mem (M.2 e he)
        exact Finset.mem_map_of_mem _ (Finset.mem_preimage.mpr he)
    have hN : IsMatching (G.induce U) N := matching_map_valEdge.mp (he.symm ▸ M.1.2.1)
    have hk : N.card = k := by rw [← Finset.card_map (valEdge U),he,M.1.2.2]
    exact ⟨⟨N,hN,hk⟩,Subtype.ext (Subtype.ext he)⟩

variable [DecidableEq V] [Fintype V]

/-- Count completions using only edges of H, with no endpoint of any
prescribed edge used again. The prescribed edges may lie outside H. -/
def fixedCompletionCount (H : SimpleGraph V) (F : Finset (Sym2 V)) (k : ℕ) : ℕ :=
  Nat.card {M : SizedMatching H k // Disjoint (covered F) (covered M.1)}

theorem fixedCompletionCount_eq_induced (H : SimpleGraph V) (F : Finset (Sym2 V)) (k : ℕ) :
    fixedCompletionCount H F k = matchingCount (H.induce (free F : Set V)) k := by
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun M : SizedMatching H k => ?_)).trans
    (inducedMatchingEquiv H (free F : Set V) k).symm
  constructor
  · intro hc e he v hv
    have h : v ∉ covered F := fun hf => Finset.disjoint_left.mp hc hf
      (mem_covered.mpr ⟨e,he,hv⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
  · intro hc
    apply Finset.disjoint_left.mpr
    intro v hv h'
    obtain ⟨e,he,he'⟩ := mem_covered.mp h'
    exact (Finset.mem_sdiff.mp (hc e he v he')).2 hv

/-- Matchings of G which contain F and have every other edge in H.
Removing F maps them injectively to the finite set of completions in H. -/
theorem containing_le_completions (G H : SimpleGraph V) (F : Finset (Sym2 V)) (k : ℕ) :
    Nat.card {J : SizedMatching G (k + F.card) //
      F ⊆ J.1 ∧ ∀ e ∈ J.1 \ F, e ∈ H.edgeSet} ≤ fixedCompletionCount H F k := by
  classical
  let f (J : {J : SizedMatching G (k + F.card) //
      F ⊆ J.1 ∧ ∀ e ∈ J.1 \ F, e ∈ H.edgeSet}) :
      {M : SizedMatching H k // Disjoint (covered F) (covered M.1)} := by
    let M := J.1.1 \ F
    have hm : IsMatching H M := ⟨J.2.2, (J.1.2.1.mono Finset.sdiff_subset).2⟩
    have hk : M.card = k := by
      have := Finset.card_sdiff_add_card_eq_card J.2.1
      rw [J.1.2.2] at this
      exact Nat.add_right_cancel this
    refine ⟨⟨M,hm,hk⟩,Finset.disjoint_left.mpr ?_⟩
    intro v hv hv'
    obtain ⟨e,he,hve⟩ := mem_covered.mp hv
    obtain ⟨j,hj,hvj⟩ := mem_covered.mp hv'
    have hjn := Finset.mem_sdiff.mp hj
    exact J.1.2.1.2 hjn.1 (J.2.1 he) (fun h => hjn.2 (h.symm ▸ he)) hvj hve
  apply Nat.card_le_card_of_injective f
  intro J J' h
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (fun M : {M : SizedMatching H k // Disjoint (covered F) (covered M.1)} =>
    M.1.1) h
  exact (Finset.sdiff_union_of_subset J.2.1).symm.trans <|
    (congrArg (· ∪ F) he).trans (Finset.sdiff_union_of_subset J'.2.1)

end KiwiLean.R552
