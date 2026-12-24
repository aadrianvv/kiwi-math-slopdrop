import KiwiLean.P25b.TightCarrier
import KiwiLean.P25a.MonadicNIP

/-! R408 §2. Every finite configuration admits a tree with uniformly
bounded guards and uniformly bounded terminal data. Operations act
on all tuple lengths, including the guard entries. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a FirstOrder FirstOrder.Language
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {b k m : ℕ}

inductive Decomposed (G : GroupOn α) (k : ℕ) : Finset α → Finset α → Prop
  | leaf {F V : Finset α} (guardSize : F.card ≤ k) (small : V.card ≤ k) : Decomposed G k F V
  | fork {F V E U D W : Finset α} {f : α → α} (guardSize : F.card ≤ k)
      (partition : V = U ∪ W) (disjoint : Disjoint U W)
      (right : Raw G F D f) (window : Window G F E U D f) (op : Joint G F V E U D W id f)
      (first : Decomposed G k E U) (second : Decomposed G k D W) : Decomposed G k F V

theorem decompose [Countable α] (cl : Closed G) (o : Oligo G Set.univ) (laws : RowLaws G)
    (cuts : ∀ W : Finset α, b ≤ W.card → TightCut G m W)
    (F V : Finset α) (hf : F.card ≤ b+m) : Decomposed G (b+m) F V := by
  by_cases small : V.card ≤ b+m
  · exact .leaf hf small
  let W := if b ≤ F.card then F else V
  have hw : b ≤ W.card := by unfold W; split <;> omega
  obtain ⟨X,A,B,a,d,ma,mb,u,w,l,r,sup,name,shape⟩ := cuts W hw
  let E := side F X ∪ A
  let D := side F Xᶜ ∪ B
  have bounds (Y : Set α) (C : Finset α) (size : C.card ≤ m)
      (ne : (side W Yᶜ).Nonempty) (sm : (side W Y ∪ C).card < W.card) :
      (side F Y ∪ C).card ≤ b+m ∧ ((side V Yᶜ).card = 0 → (side F Y ∪ C).card < F.card) := by
    by_cases big : b ≤ F.card
    · have eq : W = F := by simp [W,big]
      rw [eq] at sm
      exact ⟨sm.le.trans hf,fun _ => sm⟩
    have eq : W = V := by simp [W,big]
    rw [eq] at ne
    exact ⟨(card_union_le ..).trans (Nat.add_le_add ((side_le F Y).trans (by omega)) size),
      fun z => ((card_pos.mpr ne).ne' z).elim⟩
  obtain ⟨es,ed⟩ := bounds X A ma w l
  obtain ⟨ds,dd⟩ := bounds Xᶜ B mb (by simpa only [compl_compl] using u) r
  rw [compl_compl] at dd
  have dis : Disjoint (side V X) (side V Xᶜ) := disjoint_left.mpr
    (fun _ x y => (mem_side.mp y).2 (mem_side.mp x).2)
  have size := congrArg Finset.card (side_union V X)
  rw [card_union_of_disjoint dis] at size
  have bound : 1 + budget (b+m) (side V X).card E.card + budget (b+m) (side V Xᶜ).card D.card
      ≤ budget (b+m) V.card F.card := by
    rw [size]
    exact budget_split es ds (by omega) ed dd
  have sub : (W : Set α) ⊆ (F : Set α) ∪ V := by
    unfold W
    split
    · exact Set.subset_union_left
    exact Set.subset_union_right
  obtain ⟨f,rf,window,j⟩ := raw_joint cl o laws sup name shape ((coe_subset.mpr a).trans sub)
    ((coe_subset.mpr d).trans sub)
  exact .fork hf (side_union V X) dis rf window j
    (decompose cl o laws cuts E (side V X) es)
    (decompose cl o laws cuts D (side V Xᶜ) ds)
termination_by budget (b+m) V.card F.card
decreasing_by all_goals unfold E D at bound; omega

theorem guarded_decomposition [Countable α] [Infinite α]
    {L : Language} [L.Structure α] [Countable L.Symbols]
    (o : ∀ n : ℕ, Finite (TupleOrbits (automorphisms L α) α n))
    (h : MonadicallyNIP L α) :
    TupleLaws (automorphisms L α) ∧
      ∃ k, ∀ V, Decomposed (automorphisms L α) k ∅ V := by
  have cl := automorphisms_closed L α
  have no : NoPairCoding (automorphisms L α) Set.univ := by
    by_contra fail
    obtain ⟨σ,τ,_,_,φ,grids⟩ := formula_coding o fail
    obtain ⟨M,_,_,g⟩ := infinite_coding grids
    exact h.no_infinite_square φ M g
  have laws := no.tuple_laws o
  obtain ⟨b,m,cut⟩ := tight_cuts laws cl o
  exact ⟨laws,b+m,fun V => decompose cl (oligo_univ o) laws.rows cut ∅ V (by simp)⟩

#print axioms guarded_decomposition
end KiwiLean.P25b
