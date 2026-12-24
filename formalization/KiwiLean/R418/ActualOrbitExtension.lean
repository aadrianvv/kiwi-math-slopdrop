import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.SetTheory.Cardinal.Finite

/-! R418 §4, interpolation for actual permutation-group orbits. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G : Type*} [Group G] [MulAction G α]

abbrev TupleOrbits (G α : Type*) [Group G] [MulAction G α] (n : ℕ) :=
  MulAction.orbitRel.Quotient G (Fin n ↪ α)
abbrev SetOrbits (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (n : ℕ) :=
  MulAction.orbitRel.Quotient G (Set.powersetCard α n)

/-- On an infinite underlying set, forgetting the last entry surjects
the larger orbit set onto the smaller; oligomorphicity supplies finiteness. -/
theorem labelled_orbits_mono [Infinite α] (hfin : ∀ n : ℕ, Finite (TupleOrbits G α n)) :
    Monotone (fun n => Nat.card (TupleOrbits G α n)) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  let : Finite (TupleOrbits G α (n+1)) := hfin _
  let drop : TupleOrbits G α (n+1) → TupleOrbits G α n :=
    Quotient.map (Fin.Embedding.init (α := α)) (by
      intro x y he
      obtain ⟨g,hg⟩ := he
      exact ⟨g,by ext j; exact DFunLike.congr_fun hg j.castSucc⟩)
  apply Nat.card_le_card_of_surjective drop
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨v,hv⟩ := (Set.finite_range (x : Fin n → α)).exists_notMem
    refine ⟨Quotient.mk _ (Fin.Embedding.snoc x hv),?_⟩
    change Quotient.mk _ (Fin.Embedding.init (Fin.Embedding.snoc x hv)) = _
    rw [Fin.Embedding.init_snoc]

/-- Every n-set extends to an m-set on an infinite domain. After transporting
an extension to a chosen representative of its orbit, there are at most
m.choose n possible subobjects. No extension is assumed to be canonical. -/
theorem unlabelled_orbits_extend [Infinite α] [DecidableEq α] {n m : ℕ} (hm : n ≤ m)
    [Finite (SetOrbits G α m)] :
    Nat.card (SetOrbits G α n) ≤ Nat.card (SetOrbits G α m) * m.choose n := by
  classical
  let O := SetOrbits G α m
  let : Fintype O := Fintype.ofFinite _
  let Z (q : O) := (q.out.val.powersetCard n : Finset (Finset α))
  let send (p : Σ q : O, ↑(Z q)) : SetOrbits G α n :=
    Quotient.mk _ (⟨p.2.val, (Finset.mem_powersetCard.mp p.2.property).2⟩ : Set.powersetCard α n)
  have onto : Function.Surjective send := by
    intro qn
    induction qn using Quotient.inductionOn with
    | _ s =>
      obtain ⟨t,hst,ht⟩ := Infinite.exists_superset_card_eq s.val m (s.property.trans_le hm)
      let T : Set.powersetCard α m := ⟨t,ht⟩
      let q : O := Quotient.mk _ T
      have hh : Quotient.mk (MulAction.orbitRel G (Set.powersetCard α m)) q.out =
          Quotient.mk _ T := q.out_eq
      obtain ⟨g,hg⟩ := Quotient.exact hh
      have hg' : g • T = q.out := hg
      let S : Set.powersetCard α n := g • s
      have hinc : S.val ⊆ q.out.val := by
        rw [← hg']
        change (g • s : Set.powersetCard α n).val ⊆ (g • T : Set.powersetCard α m).val
        rw [Set.powersetCard.coe_smul,Set.powersetCard.coe_smul]
        exact Finset.smul_finset_subset_smul_finset hst
      let p : Σ q : O, ↑(Z q) := ⟨q,⟨S.val,mem_powersetCard.mpr ⟨hinc,S.property⟩⟩⟩
      refine ⟨p,?_⟩
      change Quotient.mk _ S = Quotient.mk _ s
      exact Quotient.sound ⟨g,rfl⟩
  have HC (q : O) : Nat.card (Z q) = m.choose n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Finset.card_powersetCard n q.out.val).trans (congrArg (fun r : ℕ => r.choose n) q.out.property)
  calc Nat.card (SetOrbits G α n) ≤ Nat.card (Σ q : O, ↑(Z q)) := Nat.card_le_card_of_surjective send onto
       _ = Nat.card O * m.choose n := by
         rw [Nat.card_sigma]
         simp only [HC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

end KiwiLean.R418
