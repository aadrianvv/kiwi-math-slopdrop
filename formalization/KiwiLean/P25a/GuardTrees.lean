import KiwiLean.P25a.GuardPalette
import KiwiLean.P25a.TreeCode

/-! The bounded-guard counting theorem. Each decomposition is recorded by
a finite tree. Its normalized child matches determine the parent match,
even though the same child tree can be used with many different guards. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {k : ℕ}

def Splits (G : GroupOn α) (k : ℕ) : Prop :=
  ∀ F V : Finset α, F.card ≤ k → k < V.card →
    ∃ (E D : Finset α) (X : Set α) (U W : Finset α),
      V = U ∪ W ∧ (↑U : Set α) ⊆ X ∧ (↑W : Set α) ⊆ Xᶜ ∧
      E.card ≤ k ∧ D.card ≤ k ∧ (W.card = 0 → E.card < F.card) ∧
      (U.card = 0 → D.card < F.card) ∧ Stable (guard G E) X ∧
      Independent G F E X ∧ Independent G F D Xᶜ

namespace Palette

variable (p : Palette G k)

abbrev placed (F V : Finset α) := (p.place F).val • V

inductive Describes : Finset α → Finset α → Tree p.Leaf p.Instruction → Prop
  | leaf {F V : Finset α} (l : p.Leaf)
      (move : Transport G (p.atGuard F) (p.placed F V) l.val) :
      Describes F V (.leaf l)
  | fork {F V U W : Finset α} (i : p.Instruction) {a b : Tree p.Leaf p.Instruction}
      (join : Merge G (p.atGuard F) i.1.val i.2.1.val i.2.2.val)
      (left : (↑U : Set α) ⊆ i.2.2.val) (right : (↑W : Set α) ⊆ i.2.2.valᶜ)
      (move : Transport G (p.atGuard F) (p.placed F V) (U ∪ W))
      (first : Describes i.1.val U a) (second : Describes i.2.1.val W b) :
      Describes F V (.fork i a b)

theorem unique (cl : Closed G) {F V W : Finset α} {t : Tree p.Leaf p.Instruction}
    (a : p.Describes F V t) (b : p.Describes F W t) : Transport G F V W := by
  induction t generalizing F V W with
  | leaf l =>
    cases a with
    | leaf _ h =>
      cases b with
      | leaf _ k =>
        have m := (h.trans k.symm).conj cl (G.inv_mem (p.place F).property)
        simpa only [placed,atGuard,inv_smul_smul] using m
  | fork i s t hs ht =>
    cases a with
    | fork _ j l r m a b' =>
      cases b with
      | fork _ _ l' r' m' c d =>
        have z := j l l' r r' (hs a c) (ht b' d)
        have u := ((m.trans z).trans m'.symm).conj cl (G.inv_mem (p.place F).property)
        simpa only [placed,atGuard,inv_smul_smul] using u

theorem describe (cl : Closed G) (split : Splits G k) (F V : Finset α) (hf : F.card ≤ k) :
    ∃ t, p.Describes F V t ∧ t.word.length ≤ budget k V.card F.card := by
  classical
  by_cases hv : V.card ≤ k
  · have small : (p.placed F V).card ≤ k+k := by
      rw [placed,card_smul_finset]
      omega
    obtain ⟨g,hg,e⟩ := p.compress F hf _ small
    let l : p.Leaf := ⟨_,mem_powerset.mpr e⟩
    exact ⟨_,.leaf l ⟨g,hg,rfl⟩,budget_pos ..⟩
  have fs : (p.atGuard F).card ≤ k := by simpa only [atGuard,card_smul_finset] using hf
  have vs : k < (p.placed F V).card := by simpa only [placed,card_smul_finset] using lt_of_not_ge hv
  obtain ⟨E,D,X,U,W,eq,u,w,he,hd,l,r,named,join⟩ := split _ _ fs vs
  have dis : Disjoint U W := disjoint_left.mpr (fun _ a b => w b (u a))
  have card : V.card = U.card + W.card := by
    simpa only [placed,card_smul_finset,card_union_of_disjoint dis] using congrArg Finset.card eq
  have bound : 1 + budget k U.card E.card + budget k W.card D.card ≤ budget k V.card F.card := by
    rw [card]
    simp only [atGuard,card_smul_finset] at l r
    exact budget_split he hd (by omega) l r
  have small := (card_union_le E D).trans (Nat.add_le_add he hd)
  obtain ⟨g,hg,sub⟩ := p.compress F hf _ small
  have gg := residual_le (show Closed (guard G (p.atGuard F)) from cl.fix _) hg
  rw [smul_finset_union] at sub
  have se : g • E ⊆ p.pool := subset_union_left.trans sub
  have sd : g • D ⊆ p.pool := subset_union_right.trans sub
  let i : p.Instruction := (⟨_,mem_powerset.mpr se⟩,⟨_,mem_powerset.mpr sd⟩,
    ⟨g • X,p.named se (named.conj gg.1)⟩)
  have same : g • p.atGuard F = p.atGuard F := by
    rw [smul_finset_def]
    exact (image_congr (g := id) gg.2).trans image_id
  have j : Merge G (g • p.atGuard F) (g • E) (g • D) (g • X) :=
    Merge.conj (join.1.merge join.2) cl gg.1
  rw [same] at j
  have wr := move_inside w g
  rw [Set.smul_set_compl] at wr
  have m : Transport G (p.atGuard F) (p.placed F V) (g • U ∪ g • W) :=
    ⟨g,hg,by rw [eq,smul_finset_union]⟩
  obtain ⟨a,da,ba⟩ := describe cl split (g • E) (g • U) (by rwa [card_smul_finset])
  obtain ⟨b,db,bb⟩ := describe cl split (g • D) (g • W) (by rwa [card_smul_finset])
  refine ⟨_,.fork i j (move_inside u g) wr m da db,?_⟩
  simp only [Tree.word,List.length_cons,List.length_append]
  simp only [card_smul_finset] at ba bb
  omega
termination_by budget k V.card F.card
decreasing_by all_goals simp only [card_smul_finset]; omega

end Palette

#print axioms Palette.unique
#print axioms Palette.describe
end KiwiLean.P25a
