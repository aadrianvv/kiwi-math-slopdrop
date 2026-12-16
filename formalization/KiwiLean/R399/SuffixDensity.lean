module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R399 §4: density from separators in the strict suffix

An edge may use its own cut. Its ends are on opposite *exclusive*
sides, and every later edge is entirely contained in one of the two
sides. There is no global separator hypothesis. We prove the elementary
density bound directly by induction, bypassing vertex connectivity.
In particular, simplicity is proved from the cut property rather than
assumed for the list of events.
-/

@[expose] public section

set_option autoImplicit false
open Finset

namespace KiwiLean.R399

variable {ι α : Type*} [LinearOrder ι] [DecidableEq α]

/-- Endpoints, without an orientation. -/
def ends (u v : ι → α) (t : ι) : Finset α := {u t,v t}

/-- A cut in each suffix, with at most κ−2 shared vertices. -/
structure SuffixCuts (E : Finset ι) (V : Finset α) (u v : ι → α) (κ : ℕ) : Prop where
  inside : ∀ t ∈ E, ends u v t ⊆ V
  split : ∀ t ∈ E, ∃ A B : Finset α,
    A ∪ B = V ∧ (A ∩ B).card + 2 ≤ κ ∧ u t ∈ A \ B ∧ v t ∈ B \ A ∧
    ∀ s ∈ E, t < s → ends u v s ⊆ A ∨ ends u v s ⊆ B

namespace SuffixCuts

variable {E E' : Finset ι} {V W : Finset α} {u v : ι → α} {κ : ℕ}
  (h : SuffixCuts E V u v κ)

include h

theorem restrict (hE : E' ⊆ E) (hV : W ⊆ V) (hw : ∀ t ∈ E', ends u v t ⊆ W) :
    SuffixCuts E' W u v κ := by
  refine ⟨hw,fun t ht => ?_⟩
  obtain ⟨A,B,hAB,hk,hx,hy,hs⟩ := h.split t (hE ht)
  obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
  obtain ⟨hyb,hya⟩ := mem_sdiff.mp hy
  refine ⟨A ∩ W,B ∩ W,?_,?_,?_,?_,?_⟩
  · rw [← union_inter_distrib_right,hAB,inter_eq_right.mpr hV]
  · have hh : (A ∩ W) ∩ (B ∩ W) ⊆ A ∩ B := by
      intro x hx'
      simp only [mem_inter] at hx' ⊢
      exact ⟨hx'.1.1,hx'.2.1⟩
    exact (Nat.add_le_add_right (card_le_card hh) 2).trans hk
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxa,hw t ht (by simp [ends])⟩,
      fun he => hxb (mem_inter.mp he).1⟩
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyb,hw t ht (by simp [ends])⟩,
      fun he => hya (mem_inter.mp he).1⟩
  · intro s hs' hts
    exact (hs s (hE hs') hts).imp (fun ha => subset_inter ha (hw s hs'))
      (fun hb => subset_inter hb (hw s hs'))

theorem distinct {t : ι} (ht : t ∈ E) : u t ≠ v t := by
  obtain ⟨_,_,_,_,hx,hy,_⟩ := h.split t ht
  exact fun he => (mem_sdiff.mp hx).2 (he.symm ▸ (mem_sdiff.mp hy).1)

private theorem ordered_ne {t s : ι} (ht : t ∈ E) (hs : s ∈ E) (hlt : t < s) :
    ends u v t ≠ ends u v s := by
  obtain ⟨A,B,_,_,hx,hy,hcut⟩ := h.split t ht
  intro he
  have hh := hcut s hs hlt
  rw [← he] at hh
  exact hh.elim (fun ha => (mem_sdiff.mp hy).2 (ha (by simp [ends])))
    (fun hb => (mem_sdiff.mp hx).2 (hb (by simp [ends])))

theorem injective : Set.InjOn (ends u v) (↑E : Set ι) := by
  intro t ht s hs he
  rcases lt_trichotomy t s with hlt | heq | hgt
  · exact (h.ordered_ne ht hs hlt he).elim
  · exact heq
  · exact (h.ordered_ne hs ht hgt he.symm).elim

theorem simple_bound : E.card ≤ V.card.choose 2 := by
  rw [← card_powersetCard]
  exact card_le_card_of_injOn (ends u v)
    (fun t ht => mem_powersetCard.mpr ⟨h.inside t ht,card_pair (h.distinct ht)⟩)
    h.injective

/-- All edges incident to x, except possibly one, are inside A. -/
private theorem incident_cost {t : ι} {x : α} {A : Finset α} (hx : x ∈ A)
    (ha : ∀ s ∈ E, s ≠ t → x ∈ ends u v s → ends u v s ⊆ A) :
    E.card ≤ (E.filter fun s => x ∉ ends u v s).card + A.card := by
  let S := (E.erase t).filter fun s => x ∈ ends u v s
  let f (s : ι) := if u s = x then v s else u s
  have hf (s : ι) (hs : s ∈ S) : ends u v s = {x,f s} ∧ f s ∈ A.erase x := by
    obtain ⟨hs',hxs⟩ := mem_filter.mp hs
    obtain ⟨hne,hsE⟩ := mem_erase.mp hs'
    have hsub := ha s hsE hne hxs
    have hu := h.distinct hsE
    by_cases hux : u s = x
    · subst x
      exact ⟨by simp [ends,f],mem_erase.mpr ⟨by simpa [f] using hu.symm,
        hsub (by simp [ends,f])⟩⟩
    have hvx : x = v s := by simpa [ends,Ne.symm hux] using hxs
    subst x
    exact ⟨by simp only [ends,f,ite_eq_right hu,pair_comm (u s) (v s)],
      mem_erase.mpr ⟨by simp [f,hu],hsub (by simp [ends,f,hu])⟩⟩
  have hcard : S.card ≤ (A.erase x).card := by
    refine card_le_card_of_injOn f (fun s hs => (hf s hs).2) ?_
    intro i hi j hj he
    have hS : S ⊆ E := (filter_subset _ _).trans (erase_subset _ _)
    apply h.injective (hS hi) (hS hj)
    rw [(hf i hi).1,(hf j hj).1,he]
  have hcov : E ⊆ insert t ((E.filter fun s => x ∉ ends u v s) ∪ S) := by
    intro s hs
    by_cases he : s = t
    · exact mem_insert.mpr (.inl he)
    refine mem_insert.mpr (.inr (mem_union.mpr ?_))
    by_cases hxs : x ∈ ends u v s
    · exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hs⟩,hxs⟩)
    · exact Or.inl (mem_filter.mpr ⟨hs,hxs⟩)
  have hc := (card_le_card hcov).trans (card_insert_le _ _)
  have hd := card_union_le (E.filter fun s => x ∉ ends u v s) S
  rw [card_erase_of_mem hx] at hcard
  have := card_pos.mpr ⟨x,hx⟩
  omega

/-- The extra κ-sized reserve pays for the shared vertices when splitting
at the first edge. Small sides are handled by deleting just one endpoint. -/
theorem density_strong (hv : 2*κ ≤ V.card) : E.card + 2*κ*κ ≤ 2*κ*V.card := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    rcases hv.eq_or_lt with he | hlt
    · have h₀ := h.simple_bound
      rw [Nat.choose_two_right] at h₀
      have h₁ := Nat.mul_le_mul_left V.card (Nat.sub_le V.card 1)
      have h₂ : V.card * V.card = 2 * (2*κ*κ) := by rw [← he]; ring
      rw [← he]
      have h₃ : 2*κ*(2*κ) = 2*(2*κ*κ) := by ring
      omega
    by_cases h₀ : E.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,zero_add]
      exact Nat.mul_le_mul_left _ (by omega)
    let t := E.min' h₀
    have ht : t ∈ E := min'_mem E h₀
    obtain ⟨A,B,hAB,hk,hx,hy,hcut⟩ := h.split t ht
    obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hyb,hya⟩ := mem_sdiff.mp hy
    have ha : A ⊆ V := hAB ▸ subset_union_left
    have hb : B ⊆ V := hAB ▸ subset_union_right
    have hs (s : ι) (hse : s ∈ E) (hne : s ≠ t) : ends u v s ⊆ A ∨ ends u v s ⊆ B :=
      hcut s hse (lt_of_le_of_ne (min'_le E s hse) hne.symm)
    have small {U : Finset α} {x : α} (hu : U ⊆ V) (hu' : U.card ≤ 2*κ) (hxu : x ∈ U)
        (hp : ∀ s ∈ E, s ≠ t → x ∈ ends u v s → ends u v s ⊆ U) :
        E.card + 2*κ*κ ≤ 2*κ*V.card := by
      have hcost := h.incident_cost hxu hp
      have hxv := hu hxu
      have hV : (V.erase x).card + 1 = V.card := card_erase_add_one hxv
      have hc : SuffixCuts (E.filter fun s => x ∉ ends u v s) (V.erase x) u v κ := by
        refine h.restrict (filter_subset _ _) (erase_subset _ _) ?_
        intro s hs' y hy'
        obtain ⟨hse,hn⟩ := mem_filter.mp hs'
        exact mem_erase.mpr ⟨fun he => hn (he ▸ hy'),h.inside s hse hy'⟩
      have hi := ih _ (erase_ssubset hxv) hc (by omega)
      have he := congrArg (fun z => 2*κ*z) hV
      rw [Nat.mul_add,Nat.mul_one] at he
      omega
    by_cases hA : A.card ≤ 2*κ
    · exact small ha hA hxa fun s hse hn hh =>
        (hs s hse hn).resolve_right (fun hsub => hxb (hsub hh))
    by_cases hB : B.card ≤ 2*κ
    · exact small hb hB hyb fun s hse hn hh =>
        (hs s hse hn).resolve_left (fun hsub => hya (hsub hh))
    let J (U : Finset α) := E.filter fun s => ends u v s ⊆ U
    have hJ (U : Finset α) (hU : U ⊂ V) (hu : 2*κ ≤ U.card) :
        (J U).card + 2*κ*κ ≤ 2*κ*U.card :=
      ih U hU (h.restrict (filter_subset _ _) hU.1 fun _ h' => (mem_filter.mp h').2) hu
    have h₁ := hJ A ((ssubset_iff_of_subset ha).mpr ⟨_,hb hyb,hya⟩) (by omega)
    have h₂ := hJ B ((ssubset_iff_of_subset hb).mpr ⟨_,ha hxa,hxb⟩) (by omega)
    have hcov : E.erase t ⊆ J A ∪ J B := by
      intro s hs'
      obtain ⟨hn,hse⟩ := mem_erase.mp hs'
      exact mem_union.mpr ((hs s hse hn).imp
        (fun h' => mem_filter.mpr ⟨hse,h'⟩) (fun h' => mem_filter.mpr ⟨hse,h'⟩))
    have h₃ := (card_le_card hcov).trans (card_union_le _ _)
    have h₄ := card_erase_add_one ht
    have h₅ := card_union_add_card_inter A B
    rw [hAB] at h₅
    have h₆ := congrArg (fun z => 2*κ*z) h₅
    rw [Nat.mul_add,Nat.mul_add] at h₆
    have h₇ := Nat.mul_le_mul_left (2*κ) hk
    rw [Nat.mul_add] at h₇
    omega

/-- Linear density for any finite sequence of suffix-separated edges. -/
theorem density : E.card ≤ 2*κ*V.card := by
  by_cases hv : 2*κ ≤ V.card
  · exact (Nat.le_add_right _ _).trans (h.density_strong hv)
  exact h.simple_bound.trans ((Nat.choose_le_pow _ _).trans (by
    rw [sq]
    exact Nat.mul_le_mul_right _ (le_of_not_ge hv)))

end SuffixCuts

end KiwiLean.R399
