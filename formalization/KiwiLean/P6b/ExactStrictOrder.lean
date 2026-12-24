import KiwiLean.P6a.Realizes
import Mathlib

/-! Strict antitonicity of the number of linear extensions. A missing
comparison can be reversed in a linear extension; the resulting rank
function witnesses strictness of the inclusion of extension sets. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def ranks (P : PartialOrder V) :=
  (@orders V _ _ P (Fintype.card V - 1)).filter Function.Injective

private theorem mem_ranks {P : PartialOrder V} {f : V → ℕ} :
    f ∈ ranks P ↔ Function.Injective f ∧ (∀ x, f x < Fintype.card V) ∧
      ∀ x y, P.lt x y → f x < f y := by
  let : PartialOrder V := P
  rw [ranks,mem_filter,mem_orders]
  constructor
  · rintro ⟨⟨hm,hb⟩,hi⟩
    refine ⟨hi,?_,fun _ _ h ↦ hm.strictMono_of_injective hi h⟩
    intro x
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have hh := hb x
    omega
  · rintro ⟨hi,hb,hm⟩
    have hs : StrictMono f := fun {_ _} h ↦ hm _ _ h
    exact ⟨⟨hs.monotone,fun x ↦ Nat.le_sub_one_of_lt (hb x)⟩,hi⟩

private theorem reverse_rank [P : PartialOrder V] {x y : V} (h : ¬x ≤ y) :
    ∃ f ∈ ranks P, f y < f x := by
  let r (a b : V) := a ≤ b ∨ (a ≤ y ∧ x ≤ b)
  let : IsPartialOrder V r :=
    { refl := fun _ ↦ Or.inl le_rfl
      trans := by
        rintro a b c (ha|ha) (hb|hb)
        · exact Or.inl (ha.trans hb)
        · exact Or.inr ⟨ha.trans hb.1,hb.2⟩
        · exact Or.inr ⟨ha.1,ha.2.trans hb⟩
        · exact Or.inr ⟨ha.1,hb.2⟩
      antisymm := by
        rintro a b (ha|ha) (hb|hb)
        · exact ha.antisymm hb
        · exact (h (hb.2.trans (ha.trans hb.1))).elim
        · exact (h (ha.2.trans (hb.trans ha.1))).elim
        · exact (h (ha.2.trans hb.1)).elim }
  obtain ⟨s,hs,hrs⟩ := extend_partialOrder r
  let A (a : V) := univ.filter (fun z ↦ s z a ∧ z ≠ a)
  let f (a : V) := (A a).card
  have hf {a b} (hab : s a b) (hne : a ≠ b) : f a < f b := by
    refine card_lt_card ⟨?_,?_⟩
    · intro z hz
      have hh := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_univ _,hs.trans _ _ _ hh.1 hab,?_⟩
      rintro rfl
      exact hne (hs.antisymm _ _ hab hh.1)
    · intro hsub
      exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ a,hab,hne⟩))).2.2 rfl
  refine ⟨f,mem_ranks.mpr ⟨?_,?_,?_⟩,hf (hrs y x (.inr ⟨le_rfl,le_rfl⟩))
    (fun he ↦ h he.symm.le)⟩
  · intro a b he
    by_contra hne
    rcases hs.total a b with hab|hab
    · exact (hf hab hne).ne he
    · exact (hf hab (Ne.symm hne)).ne he.symm
  · intro a
    change (A a).card < _
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun ha ↦ (mem_filter.mp (ha (mem_univ a))).2.2 rfl⟩
  · intro a b hab
    exact hf (hrs a b (.inl hab.le)) hab.ne

theorem extensions_strict [P : PartialOrder V] (Q : PartialOrder V)
    (h : ∀ a b, P.lt a b → Q.lt a b) {x y : V} (hxy : ¬P.le x y) (hq : Q.lt x y) :
    @extensions V _ _ Q < @extensions V _ _ P := by
  change (ranks Q).card < (ranks P).card
  apply card_lt_card
  constructor
  · intro f hf
    obtain ⟨hi,hb,hm⟩ := mem_ranks.mp hf
    exact mem_ranks.mpr ⟨hi,hb,fun a b hab ↦ hm a b (h a b hab)⟩
  · intro hs
    obtain ⟨f,hf,hyx⟩ := reverse_rank (P := P) hxy
    exact hyx.not_ge ((mem_ranks.mp (hs hf)).2.2 x y hq).le

#print axioms extensions_strict
end
end KiwiLean.P6b.Exact
