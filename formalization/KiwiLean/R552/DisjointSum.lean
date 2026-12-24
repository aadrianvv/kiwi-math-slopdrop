import KiwiLean.R552.MatchingBridges
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Finprod

/-! # Exact matching counts under graph isomorphisms and disjoint sums -/

set_option autoImplicit false
open Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V W : Type*}

private theorem map_indep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    H.IsIndepSet (S.map e.toEquiv.toEmbedding : Set W) := by
  intro u hu v hv hn ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
  exact hS hx hy (fun he => hn (congrArg e he)) (e.map_adj_iff.mp ha)

def indepIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    {S : Finset V // G.IsNIndepSet k S} ≃ {S : Finset W // H.IsNIndepSet k S} where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding,⟨map_indep e S.2.isIndepSet,
    (Finset.card_map _).trans S.2.card_eq⟩⟩
  invFun S := ⟨S.1.map e.symm.toEquiv.toEmbedding,⟨map_indep e.symm S.2.isIndepSet,
    (Finset.card_map _).trans S.2.card_eq⟩⟩
  left_inv S := by
    apply Subtype.ext
    change (S.1.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S.1
    rw [Finset.map_map]
    have he : e.toEquiv.toEmbedding.trans e.symm.toEquiv.toEmbedding = Function.Embedding.refl V :=
      Function.Embedding.ext fun i => e.symm_apply_apply i
    rw [he,Finset.map_refl]
  right_inv S := by
    apply Subtype.ext
    change (S.1.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = S.1
    rw [Finset.map_map]
    have he : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding = Function.Embedding.refl W :=
      Function.Embedding.ext fun i => e.apply_symm_apply i
    rw [he,Finset.map_refl]

def matchingIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    SizedMatching G k ≃ SizedMatching H k := by
  classical
  exact (lineEquiv G k).trans ((indepIso e.lineGraph k).trans (lineEquiv H k).symm)

theorem matchingCount_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : matchingCount G k = matchingCount H k :=
  Nat.card_congr (matchingIso e k)

theorem matchingPolynomial_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : matchingPolynomial G = matchingPolynomial H := by
  classical
  ext k
  simpa only [coeff_matchingPolynomial] using matchingCount_iso e k

def lineSum (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lineGraph ⊕g H.lineGraph ≃g (G ⊕g H).lineGraph where
  toEquiv := (edgeSetSumEquiv (G := G) (H := H)).symm
  map_rel_iff' := by
    intro e f
    rw [lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne,v,hve,hvf⟩
      rcases e with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩ <;>
        rcases f with ⟨⟨c,d⟩,hcd⟩ | ⟨⟨c,d⟩,hcd⟩
      · change G.lineGraph.Adj _ _
        refine lineGraph_adj_iff_exists.mpr ⟨fun h => hne (congrArg _ (congrArg Sum.inl h)),?_⟩
        rcases v with v | v
        · change Sum.inl v ∈ s(Sum.inl a, Sum.inl b) at hve
          change Sum.inl v ∈ s(Sum.inl c, Sum.inl d) at hvf
          exact ⟨v,by simpa only [Sym2.mem_iff,Sum.inl.injEq] using hve,
            by simpa only [Sym2.mem_iff,Sum.inl.injEq] using hvf⟩
        · change Sum.inr v ∈ s(Sum.inl a, Sum.inl b) at hve
          simp only [Sym2.mem_iff,Sum.inr_ne_inl,or_self] at hve
      · rcases v with v | v
        · change Sum.inl v ∈ s(Sum.inr c, Sum.inr d) at hvf
          simp only [Sym2.mem_iff,Sum.inl_ne_inr,or_self] at hvf
        · change Sum.inr v ∈ s(Sum.inl a, Sum.inl b) at hve
          simp only [Sym2.mem_iff,Sum.inr_ne_inl,or_self] at hve
      · rcases v with v | v
        · change Sum.inl v ∈ s(Sum.inr a, Sum.inr b) at hve
          simp only [Sym2.mem_iff,Sum.inl_ne_inr,or_self] at hve
        · change Sum.inr v ∈ s(Sum.inl c, Sum.inl d) at hvf
          simp only [Sym2.mem_iff,Sum.inr_ne_inl,or_self] at hvf
      · change H.lineGraph.Adj _ _
        refine lineGraph_adj_iff_exists.mpr ⟨fun h => hne (congrArg _ (congrArg Sum.inr h)),?_⟩
        rcases v with v | v
        · change Sum.inl v ∈ s(Sum.inr a, Sum.inr b) at hve
          simp only [Sym2.mem_iff,Sum.inl_ne_inr,or_self] at hve
        · change Sum.inr v ∈ s(Sum.inr a, Sum.inr b) at hve
          change Sum.inr v ∈ s(Sum.inr c, Sum.inr d) at hvf
          exact ⟨v,by simpa only [Sym2.mem_iff,Sum.inr.injEq] using hve,
            by simpa only [Sym2.mem_iff,Sum.inr.injEq] using hvf⟩
    · intro he
      rcases e with ⟨⟨a,b⟩,hab⟩ | ⟨⟨a,b⟩,hab⟩ <;>
        rcases f with ⟨⟨c,d⟩,hcd⟩ | ⟨⟨c,d⟩,hcd⟩
      · obtain ⟨hne,v,hve,hvf⟩ := lineGraph_adj_iff_exists.mp (SimpleGraph.sum_adj_inl.mp he)
        refine ⟨fun h => hne (Sum.inl.inj ((edgeSetSumEquiv (G := G) (H := H)).symm.injective h)),
          Sum.inl v,?_ ,?_⟩
        · change Sum.inl v ∈ s(Sum.inl a, Sum.inl b)
          simpa only [Sym2.mem_iff,Sum.inl.injEq] using hve
        · change Sum.inl v ∈ s(Sum.inl c, Sum.inl d)
          simpa only [Sym2.mem_iff,Sum.inl.injEq] using hvf
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ he)
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ he.symm)
      · obtain ⟨hne,v,hve,hvf⟩ := lineGraph_adj_iff_exists.mp (SimpleGraph.sum_adj_inr.mp he)
        refine ⟨fun h => hne (Sum.inr.inj ((edgeSetSumEquiv (G := G) (H := H)).symm.injective h)),
          Sum.inr v,?_ ,?_⟩
        · change Sum.inr v ∈ s(Sum.inr a, Sum.inr b)
          simpa only [Sym2.mem_iff,Sum.inr.injEq] using hve
        · change Sum.inr v ∈ s(Sum.inr c, Sum.inr d)
          simpa only [Sym2.mem_iff,Sum.inr.injEq] using hvf

private theorem left_indep {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V ⊕ W)} (hS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W))) :
    G.IsIndepSet (S.toLeft : Set V) := by
  intro a ha b hb hn he
  exact hS (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)
    (fun h => hn (Sum.inl.inj h)) (SimpleGraph.sum_adj_inl.mpr he)

private theorem right_indep {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V ⊕ W)} (hS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W))) :
    H.IsIndepSet (S.toRight : Set W) := by
  intro a ha b hb hn he
  exact hS (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
    (fun h => hn (Sum.inr.inj h)) (SimpleGraph.sum_adj_inr.mpr he)

private theorem sum_indep {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {T : Finset W}
    (hS : G.IsIndepSet (S : Set V)) (hT : H.IsIndepSet (T : Set W)) :
    (G ⊕g H).IsIndepSet (S.disjSum T : Set (V ⊕ W)) := by
  intro a ha b hb hn he
  rcases a with a | a <;> rcases b with b | b
  · exact hS (Finset.inl_mem_disjSum.mp ha) (Finset.inl_mem_disjSum.mp hb)
      (fun h => hn (congrArg Sum.inl h)) (SimpleGraph.sum_adj_inl.mp he)
  · exact SimpleGraph.not_adj_sum_inl_inr _ _ he
  · exact SimpleGraph.not_adj_sum_inl_inr _ _ he.symm
  · exact hT (Finset.inr_mem_disjSum.mp ha) (Finset.inr_mem_disjSum.mp hb)
      (fun h => hn (congrArg Sum.inr h)) (SimpleGraph.sum_adj_inr.mp he)

def indepSplit (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    {S : Finset (V ⊕ W) // (G ⊕g H).IsNIndepSet k S} ≃
      Σ i : Finset.antidiagonal k,
        {S : Finset V // G.IsNIndepSet i.1.1 S} × {T : Finset W // H.IsNIndepSet i.1.2 T} where
  toFun S :=
    ⟨⟨(S.1.toLeft.card,S.1.toRight.card),Finset.mem_antidiagonal.mpr
      (S.1.card_toLeft_add_card_toRight.trans S.2.card_eq)⟩,
      ⟨⟨S.1.toLeft, ⟨left_indep S.2.isIndepSet,rfl⟩⟩,
        ⟨S.1.toRight,⟨right_indep S.2.isIndepSet,rfl⟩⟩⟩⟩
  invFun M :=
    ⟨M.2.1.1.disjSum M.2.2.1, ⟨sum_indep M.2.1.2.isIndepSet M.2.2.2.isIndepSet,
      by rw [Finset.card_disjSum,M.2.1.2.card_eq,M.2.2.2.card_eq]
         exact Finset.mem_antidiagonal.mp M.1.2⟩⟩
  left_inv S := Subtype.ext S.1.toLeft_disjSum_toRight
  right_inv M := by
    obtain ⟨i,S,T⟩ := M
    have h₁ := Finset.toLeft_disjSum (s := S.1) (t := T.1)
    have h₂ := Finset.toRight_disjSum (s := S.1) (t := T.1)
    have hi : (⟨((S.1.disjSum T.1).toLeft.card,(S.1.disjSum T.1).toRight.card),by
      rw [h₁,h₂,S.2.card_eq,T.2.card_eq]; exact i.2⟩ : Finset.antidiagonal k) = i := by
      apply Subtype.ext
      change ((S.1.disjSum T.1).toLeft.card,(S.1.disjSum T.1).toRight.card) = i.val
      rw [h₁,h₂,S.2.card_eq,T.2.card_eq]
    apply Sigma.ext hi
    have aux (i j : Finset.antidiagonal k) (h : i = j)
        (S : {S : Finset V // G.IsNIndepSet i.1.1 S})
        (T : {T : Finset W // H.IsNIndepSet i.1.2 T})
        (S' : {S : Finset V // G.IsNIndepSet j.1.1 S})
        (T' : {T : Finset W // H.IsNIndepSet j.1.2 T})
        (hS : S.1 = S'.1) (hT : T.1 = T'.1) : HEq (S,T) (S',T') := by
      subst j
      exact heq_of_eq (Prod.ext (Subtype.ext hS) (Subtype.ext hT))
    exact aux _ _ hi _ _ _ _ h₁ h₂

/-- A matching in two disjoint graphs is uniquely split by its two sizes. -/
def matchingSplit (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    SizedMatching (G ⊕g H) k ≃
      Σ i : Finset.antidiagonal k, SizedMatching G i.1.1 × SizedMatching H i.1.2 := by
  classical
  exact (lineEquiv (G ⊕g H) k).trans
    ((indepIso (lineSum G H).symm k).trans
      ((indepSplit G.lineGraph H.lineGraph k).trans
        (Equiv.sigmaCongrRight fun i => Equiv.prodCongr (lineEquiv G i.1.1).symm
          (lineEquiv H i.1.2).symm)))

theorem matchingPolynomial_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    matchingPolynomial (G ⊕g H) = matchingPolynomial G * matchingPolynomial H := by
  classical
  ext k
  rw [Polynomial.coeff_mul,coeff_matchingPolynomial,matchingCount_eq_card,
    Fintype.card_congr (matchingSplit G H k),Fintype.card_sigma]
  simp only [coeff_matchingPolynomial,Fintype.card_prod,matchingCount_eq_card]
  exact Finset.sum_coe_sort (Finset.antidiagonal k) (fun i =>
    Fintype.card (SizedMatching G i.1) * Fintype.card (SizedMatching H i.2))

end KiwiLean.R552
