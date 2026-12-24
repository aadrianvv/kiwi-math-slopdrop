import KiwiLean.R412.SearchForestPolynomial
import KiwiLean.R412.SearchRawLP

/-! The forest used literally by every prepared row. There is no assumption
that the guessed row is geometrically correct: the hair graph over the original
connected source is connected for every choice of clue labels. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
theorem nodup_sum_names {A B:Type} (l:List A) (v:List B) (hl:l.Nodup) (hv:v.Nodup) :
    (l.map Sum.inl++v.map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨hl.map (fun _ _ h=>Sum.inl.inj h),hv.map (fun _ _ h=>Sum.inr.inj h),?_⟩
  intro x hx y hy; obtain ⟨_,_,rfl⟩:=List.mem_map.mp hx; obtain ⟨_,_,rfl⟩:=List.mem_map.mp hy
  exact fun h=>nomatch h
theorem nodup_subnames {A:Type} (P:A→Prop) [DecidablePred P] (l:List A) (hl:l.Nodup) :
    (l.filterMap fun x=>if h:P x then some (⟨x,h⟩:{x//P x}) else none).Nodup := by
  have one (x:A) (z:{x//P x}) (hz:z∈(if h:P x then some (⟨x,h⟩:{x//P x}) else none)) : z.val=x := by
    by_cases h:P x
    · simp [h] at hz; cases hz; rfl
    simp [h] at hz
  exact List.Nodup.filterMap (fun x y z hx hy=>(one x z hx).symm.trans (one y z hy)) hl
theorem rawNodes_unique {h:ℕ} (b:Shape h) : (Executable.rawNodes b).Nodup := by
  refine nodup_sum_names _ _ (nodup_sum_names _ _ (List.nodup_finRange _) ?_) ?_
  · exact nodup_subnames _ _ (List.nodup_finRange _)
  exact (nodup_subnames _ _ (List.nodup_finRange _)).product (by decide : [false,true].Nodup)
theorem points_unique {h:ℕ} (b:Shape h) {X:Type} (xs:List X) (hx:xs.Nodup) : (b.points xs).Nodup :=
  nodup_sum_names _ _ hx (rawNodes_unique b)
theorem every_augmented {h:ℕ} (b:Shape h) {X:Type} [DecidableEq X] (g:Adj X) (G:SimpleGraph X)
    (H:Represents g G) (c:b.Clues X) : Represents (b.augmented g c) (Hair.graph G c.1) := by
  rintro (x|x) (y|y)
  · exact H x y
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  exact ⟨Bool.false_ne_true,False.elim⟩
theorem augmented_size {h:ℕ} (b:Shape h) (X:Type) [Fintype X] :
    Fintype.card (b.Points (X:=X))≤Fintype.card X+4*h := by
  change Fintype.card (X⊕b.Nodes)≤_
  rw [Fintype.card_sum]
  exact Nat.add_le_add_left b.sizes.1 _
theorem add_independent_size (n d:ℕ) : n+d+2≤(n+2)^(d+2) := by
  have h:d+1≤(n+2)^(d+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (n+2)*(d+1) := by nlinarith
    _ ≤ (n+2)*(n+2)^(d+1) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ]; ring
theorem all_prepared_forests (h:ℕ) : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (g:Adj X) (xs:List X) (o:X) (G:SimpleGraph X) (c:b.Clues X),
    (∀x,x∈xs)→xs.Nodup→Represents g G→G.Connected→2≤Fintype.card X→
    let a:=meteredForest (b.augmented g c) (b.points xs) (.inl o)
    a.1=Shape.PreparedRow.rowRecords (b:=b) (g:=g) (xs:=xs) (c:=c) o ∧
    a.2≤(Fintype.card X+2)^K := by
  obtain ⟨k,hk⟩:=metered_forest_polynomial
  refine ⟨(4*h+2)*k,?_⟩
  intro X _ _ b g xs o G c hv hx H hg hn
  have hn':2≤Fintype.card (b.Points (X:=X)) := by
    change 2≤Fintype.card (X⊕b.Nodes); rw [Fintype.card_sum]; omega
  have res:=hk (b.augmented g c) (b.points xs) (.inl o) (Hair.graph G c.1) (b.points_complete hv)
    (points_unique b xs hx) (every_augmented b g G H c) (Hair.connected G c.1 hg) hn'
  refine ⟨res.1,res.2.trans ?_⟩
  have hbase: Fintype.card (b.Points (X:=X))+2≤(Fintype.card X+2)^(4*h+2) :=
    (Nat.add_le_add_right (augmented_size b X) 2).trans (add_independent_size _ _)
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _
#print axioms points_unique
#print axioms every_augmented
#print axioms all_prepared_forests
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

