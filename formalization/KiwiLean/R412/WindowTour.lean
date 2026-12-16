import KiwiLean.R412.ForestLoad

/-!
# R412: visiting the preimage of a short segment

Parameter order costs only the width of the parameter interval
under the inverse inequality. Return to the anchor after every
piece. This costs two anchor radii per piece and allows arbitrary
overlap and repetitions between segments and auxiliary vertices.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X : Type*} {G : SimpleGraph X} {S T : Finset X}
  {a : X} {D B : ℝ} {R : ℕ}

def Segment (G : SimpleGraph X) (S : Finset X) (D : ℝ) :=
  ∃ t : X → ℝ, (∀ x ∈ S, t x ∈ Set.Icc 0 D) ∧
    ∀ x ∈ S, ∀ y ∈ S, gd G x y ≤ |t x - t y|

theorem Segment.mono (h : Segment G S D) (ht : T ⊆ S) : Segment G T D := by
  obtain ⟨t,hw,hi⟩ := h
  exact ⟨t,fun x hx => hw x (ht hx),fun x hx y hy => hi x (ht hx) y (ht hy)⟩

theorem segment_chain {t : X → ℝ}
    (hw : ∀ x ∈ S, t x ∈ Set.Icc 0 D)
    (hi : ∀ x ∈ S, ∀ y ∈ S, gd G x y ≤ |t x - t y|)
    (hR : ∀ x ∈ S, G.dist a x ≤ R) (q : List X) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ l : List X, (∀ y ∈ S, y ∈ x::l) ∧
      (∀ y ∈ q, y ∈ x::l) ∧ variation G (x::l) ≤ D-t x+R+variation G (a::q) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,ht⟩ := S.exists_min_image t hn
    refine ⟨x,hx,?_⟩
    rcases (S.erase x).eq_empty_or_nonempty with h|h
    · refine ⟨a::q,fun y hy => List.mem_cons.mpr (.inl ?_),fun _ hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy),?_⟩
      · by_contra he
        exact notMem_empty y (h ▸ mem_erase.mpr ⟨he,hy⟩ : y ∈ (∅ : Finset X))
      · rw [variation,gd_sym]
        have hr : gd G a x ≤ R := by unfold gd; exact_mod_cast hR x hx
        linarith [(hw x hx).2]
    have he := erase_subset x S
    obtain ⟨y,hy,l,hl,hq,hv⟩ := ih _ (erase_ssubset hx)
      (fun z hz => hw z (he hz)) (fun z hz w hq => hi z (he hz) w (he hq))
      (fun z hz => hR z (he hz)) h
    refine ⟨y::l,fun z hz => List.mem_cons.mpr
      (or_iff_not_imp_left.mpr fun hne => hl z (mem_erase.mpr ⟨hne,hz⟩)),fun _ hy => List.mem_cons_of_mem _ (hq _ hy),?_⟩
    have hu := hi x hx y (he hy)
    rw [abs_of_nonpos (sub_nonpos.mpr (ht y (he hy)))] at hu
    rw [variation]
    linarith

theorem Segment.trip (H : Segment G S D) (hd : 0 ≤ D)
    (hR : ∀ x ∈ S, G.dist a x ≤ R) (q : List X) :
    ∃ l : List X, (∀ y ∈ S, y ∈ l) ∧ (∀ y ∈ q, y ∈ l) ∧
      variation G (a::l) ≤ 2*R+D+variation G (a::q) := by
  rcases S.eq_empty_or_nonempty with h|hn
  · exact ⟨q,by simp [h],fun _ h => h,le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨t,hw,hi⟩ := H
  have H' : ∃ x ∈ S, ∃ l : List X, (∀ y ∈ S, y ∈ x::l) ∧
      (∀ y ∈ q, y ∈ x::l) ∧ variation G (x::l) ≤ D-t x+R+variation G (a::q) :=
    segment_chain hw hi hR q hn
  obtain ⟨x,hx,l,hl,hq,hv⟩ := H'
  refine ⟨x::l,hl,hq,?_⟩
  have hr : gd G a x ≤ R := by unfold gd; exact_mod_cast hR x hx
  rw [variation]
  linarith [(hw x hx).1]

def Pieces (G : SimpleGraph X) (S : Finset X) (B D : ℝ) :=
  ∃ U : Finset (Finset X), (U.card : ℝ) ≤ B ∧ (∀ x ∈ S, ∃ T ∈ U, x ∈ T) ∧
    ∀ T ∈ U, Segment G T D

theorem Pieces.tour (H : Pieces G S B D) (hd : 0 ≤ D) (a : X) (R : ℕ) :
    Tour G a (localSet G a R S) (B*(2*R+D)) := by
  obtain ⟨U,hu,hc,hs⟩ := H
  suffices he : ∃ l : List X,
      (∀ T ∈ U, ∀ x ∈ localSet G a R T, x ∈ l) ∧
      variation G (a::l) ≤ U.card*(2*R+D) by
    obtain ⟨l,hl,hv⟩ := he
    refine ⟨l,fun x hx => ?_,hv.trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩
    obtain ⟨hx',hr⟩ := mem_filter.mp hx
    obtain ⟨T,ht,he⟩ := hc x hx'
    exact hl T ht x (mem_filter.mpr ⟨he,hr⟩)
  clear hu hc
  induction U using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [variation]⟩
  | @insert T U ht ih =>
    obtain ⟨q,hq,hv⟩ := ih (fun V h => hs V (mem_insert_of_mem h))
    have hj := (hs T (mem_insert_self ..)).mono (filter_subset (fun x => G.dist a x ≤ R) T)
    obtain ⟨l,hl,hq',hv'⟩ := hj.trip hd (a := a) (R := R)
      (fun _ hx => (mem_filter.mp hx).2) q
    refine ⟨l,?_,?_⟩
    · intro V hm x hx
      rcases mem_insert.mp hm with rfl|hm
      · exact hl x hx
      exact hq' x (hq V hm x hx)
    · rw [card_insert_of_notMem ht,Nat.cast_succ]
      linarith

end KiwiLean.R412.Routing
