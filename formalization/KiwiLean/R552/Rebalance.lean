import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rebalancing arbitrary partial labels

Keep min(k,d) vertices of each fiber of size k and bijectively fill
the other slots. The total number of changed or initially unassigned
labels is at most the sum of deficiencies, counted once.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] {d : ℕ}

def population (L : V → Option C) (c : C) := univ.filter (fun v => L v = some c)

def changes (L : V → Option C) (e : V ≃ C × Fin d) :=
  univ.filter (fun v => L v ≠ some (e v).1)

omit [Fintype C] in
lemma assigned_to {L : V → Option C} {S : C → Finset V}
    (hs : ∀ c, S c ⊆ population L c) (c : C) (w : ↥(S c)) : L w.1 = some c :=
  (mem_filter.mp (hs c w.2)).2

theorem rebalance (L : V → Option C) (hn : Fintype.card V = Fintype.card C * d) :
    ∃ e : V ≃ C × Fin d, (changes L e).card ≤ ∑ c, (d - (population L c).card) := by
  classical
  choose S hs hc using (fun c : C => exists_subset_card_eq
    (min_le_right d (population L c).card))
  have hi (c : C) : Nonempty (↥(S c) ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin,hc]
    exact min_le_left _ _
  let slot (c : C) := (hi c).some
  let base : V ≃ C × Fin d := Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,hn])
  let I := Σ c : C, ↥(S c)
  let f (i : I) := base i.2.1
  let g (i : I) := (i.1,slot i.1 i.2)
  have hf : Function.Injective f := by
    rintro ⟨c,u⟩ ⟨k,v⟩ he
    have hu : u.1 = v.1 := base.injective he
    have hck : c = k := Option.some.inj
      ((assigned_to hs c u).symm.trans ((congrArg L hu).trans (assigned_to hs k v)))
    subst k
    rw [show u = v from Subtype.ext hu]
  have hg : Function.Injective g := by
    rintro ⟨c,u⟩ ⟨k,v⟩ he
    have hck : c = k := congrArg Prod.fst he
    subst k
    rw [show u = v from (slot c).injective (congrArg Prod.snd he)]
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let e := base.trans π
  refine ⟨e,?_⟩
  let R := univ.filter (fun v => L v = some (e v).1)
  have hgood (i : I) : i.2.1 ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change L i.2.1 = some (π (f i)).1
    rw [hπ]
    exact assigned_to hs i.1 i.2
  have hsize : Fintype.card I ≤ R.card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun i : I => (⟨i.2.1,hgood i⟩ : ↥R))
    intro i j h
    exact hf (congrArg base (congrArg Subtype.val h))
  have hsplit : R.card + (changes L e).card = Fintype.card V := by
    unfold R changes
    rw [card_filter_add_card_filter_not,card_univ]
  have hsum : Fintype.card I + (∑ c, (d - (population L c).card)) = Fintype.card V := by
    dsimp [I]
    rw [Fintype.card_sigma,← sum_add_distrib,hn,show Fintype.card C * d = ∑ _c : C, d by
      rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id]]
    apply sum_congr rfl
    intro c _
    rw [Fintype.card_coe,hc]
    omega
  omega

#print axioms rebalance
end KiwiLean.R552.Rounding
