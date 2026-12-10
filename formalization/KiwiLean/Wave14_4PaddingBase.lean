module

public import KiwiLean.Wave14_4LinkOps
import Mathlib.Tactic.NormNum

/-! Base cases for the two-dimension padding link of the Novik–Zheng facet recursion. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open Finset

private def CardCap (k : ℕ) (F : FacetFamily) : Prop := ∀ f ∈ F, f.card ≤ k

private theorem cap_empty (k : ℕ) : CardCap k ∅ := by
  simp [CardCap]

private theorem cap_union {k : ℕ} {F G : FacetFamily} (hF : CardCap k F) (hG : CardCap k G) :
    CardCap k (F ∪ G) :=
  fun f hf => (mem_union.mp hf).elim (hF f) (hG f)

private theorem cap_cone {k : ℕ} {F : FacetFamily} (hF : CardCap k F) (a : ℤ) :
    CardCap (k+1) (coneFacets F a) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
  exact (card_insert_le ..).trans (Nat.add_le_add_right (hF g hg) 1)

private theorem cap_negate {k : ℕ} {F : FacetFamily} (hF : CardCap k F) :
    CardCap k (negateFacets F) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
  simpa only [card_map] using hF g hg

private theorem cap_boundary {k : ℕ} {F : FacetFamily} (hF : CardCap (k+1) F) :
    CardCap k (boundaryRidges F) := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := mem_biUnion.mp (mem_filter.mp hf).1
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hfg
  have hele := hF g hg
  rw [← card_erase_add_one hx] at hele
  omega

private theorem cap_signed (start k : ℕ) : CardCap k (signedFacets start k) := by
  induction k with
  | zero => simp [CardCap, signedFacets]
  | succ k ih =>
    rw [signedFacets]
    exact cap_union (cap_cone ih _) (cap_cone ih _)

private theorem cap_cycle (n : ℕ) : CardCap 2 (cycleFacets n) := by
  let path := ((Finset.range n).filter (fun i => 0 < i)).image
    (fun i : ℕ => ({(i:ℤ),((i+1:ℕ):ℤ)} : Facet))
  have hc : CardCap 2 path := by
    intro f hf
    obtain ⟨_, _, rfl⟩ := mem_image.mp hf
    exact card_le_two
  change CardCap 2 (path ∪ negateFacets path ∪ _)
  apply cap_union (cap_union hc (cap_negate hc))
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact card_le_two
  · obtain rfl := mem_singleton.mp hf
    exact card_le_two

private theorem cap_ambient (n : ℕ) :
    (∀ d, CardCap (d+1) (deltaFacets d n)) ∧ (∀ d i, CardCap (d+1) (ballFacets d n i)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hδ (d : ℕ) : CardCap (d+1) (deltaFacets d n) := by
      rw [deltaFacets_eq]
      split
      · rename_i he
        subst d
        exact cap_cycle n
      split
      · rename_i he
        rw [← he]
        exact cap_signed 1 n
      split
      · exact cap_empty _
      · rename_i hn
        have earlier := ih (n-1) (by omega)
        rw [growFacets]
        exact cap_union (cap_union (fun f hf => earlier.1 d f (mem_sdiff.mp (mem_sdiff.mp hf).1).1)
          (cap_cone (cap_boundary (earlier.2 d _)) _))
          (cap_cone (cap_negate (cap_boundary (earlier.2 d _))) _)
    refine ⟨hδ, fun d i => ?_⟩
    rw [ballFacets_eq]
    split
    · exact cap_empty _
    split
    · exact fun f hf => hδ d f (mem_sdiff.mp hf).1
    split
    · rename_i hd
      subst d
      intro f hf
      obtain rfl := mem_singleton.mp hf
      exact card_le_two
    split
    · exact cap_empty _
    · rename_i hn
      have earlier := (ih (n-1) (by omega)).2
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun hd => hn (Or.inl hd))
      subst d
      exact cap_union (cap_cone (earlier k i) _) (cap_cone (cap_negate (earlier k (i-1))) _)

private theorem link_at_card_cap {s : Facet} {F : FacetFamily} (h : CardCap s.card F) :
    facetLink s F = if s ∈ F then {∅} else ∅ := by
  ext t
  rw [mem_facetLink]
  constructor
  · rintro ⟨f, hf, hs, rfl⟩
    have he := eq_of_subset_of_card_le hs (h f hf)
    subst f
    simp [hf]
  · by_cases hs : s ∈ F
    · simp only [ite_eq_left hs, mem_singleton]
      rintro rfl
      exact ⟨s, hs, Subset.rfl, Finset.sdiff_self _⟩
    · simp [hs]

private theorem padding_wide_card (sign : Bool) : (paddingFace true sign).card = 4 := by
  cases sign <;> decide +kernel

private theorem padding_narrow_card (sign : Bool) : (paddingFace false sign).card = 2 := by
  cases sign <;> decide +kernel

private theorem wide_lacks_apex (sign : Bool) {N : ℕ} (hN : 4 < N) :
    (N : ℤ) ∉ paddingFace true sign ∧ -(N : ℤ) ∉ paddingFace true sign := by
  have hneg : paddingFace true false = ({-1,-2,3,-4} : Facet) := by decide +kernel
  have hpos : paddingFace true true = ({1,2,-3,4} : Facet) := by decide +kernel
  cases sign <;> simp [hneg, hpos] <;> omega

private theorem wide_mem_delta (sign : Bool) {n : ℕ} (hn : 2 ≤ n) :
    paddingFace true sign ∈ deltaFacets 3 (n+2) :=
  delta_facet_retained_forever (D := 3) (M := 4) (N := n+2)
    (by decide) (by decide) (by omega)
    (by cases sign <;> decide +kernel) (by cases sign <;> decide +kernel)

private theorem narrow_mem_cycle (sign : Bool) {n : ℕ} (hn : 2 ≤ n) :
    paddingFace false sign ∈ cycleFacets n := by
  let path := ((Finset.range n).filter (fun i => 0 < i)).image
    (fun i : ℕ => ({(i:ℤ),((i+1:ℕ):ℤ)} : Facet))
  have hp : ({1,2} : Facet) ∈ path :=
    mem_image.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩, rfl⟩
  change paddingFace false sign ∈ path ∪ negateFacets path ∪ _
  apply mem_union_left
  cases sign
  · exact mem_union_right _ (mem_image.mpr ⟨{1,2}, hp, rfl⟩)
  · exact mem_union_left _ hp

private theorem narrow_mem_delta (sign : Bool) {n : ℕ} (hn : 2 ≤ n) :
    paddingFace false sign ∈ deltaFacets 1 n := by
  rw [deltaFacets_eq, ite_eq_left rfl]
  exact narrow_mem_cycle sign hn

/-- The two selected cycle-edge links agree with the links of the padded tetrahedral facets. -/
theorem pad_cycle_base {n : ℕ} (hn : 2 ≤ n) :
    PadRel (deltaFacets 3 (n+2)) (deltaFacets 1 n) := by
  intro sign
  have hW : CardCap (paddingFace true sign).card (deltaFacets 3 (n+2)) := by
    rw [padding_wide_card]; exact (cap_ambient (n+2)).1 3
  have hN : CardCap (paddingFace false sign).card (deltaFacets 1 n) := by
    rw [padding_narrow_card]; exact (cap_ambient n).1 1
  rw [link_at_card_cap hW, link_at_card_cap hN, ite_eq_left (wide_mem_delta sign hn),
    ite_eq_left (narrow_mem_delta sign hn)]
  rfl

private theorem wide_ball01_lacks (sign : Bool) {n : ℕ} (hn : 2 ≤ n) {j : ℤ}
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ 1) : paddingFace true sign ∉ ballFacets 3 (n+2) j := by
  by_cases h : n = 2
  · subst n
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> cases sign <;> decide +kernel
  · intro hf
    rw [ballFacets_eq, ite_eq_right (not_lt.mpr hj₀),
      ite_eq_right (show ¬(3%2=1 ∧ j=((3+1)/2:ℕ)) by norm_num; omega),
      ite_eq_right (by decide : (3 : ℕ) ≠ 1), ite_eq_right (show ¬(3=0 ∨ n+2=0) by omega)] at hf
    obtain ⟨hp, hm⟩ := wide_lacks_apex sign (show 4 < n+2 by omega)
    rcases mem_union.mp hf with hf | hf
    · obtain ⟨_, _, he⟩ := mem_image.mp hf
      exact hp (he ▸ mem_insert_self _ _)
    · obtain ⟨_, _, he⟩ := mem_image.mp hf
      exact hm (he ▸ mem_insert_self _ _)

private theorem narrow_ball0_lacks (sign : Bool) (n : ℕ) :
    paddingFace false sign ∉ ballFacets 1 n 0 := by
  have hb : ballFacets 1 n 0 = {{-1,(n:ℤ)}} := by rw [ballFacets_eq]; norm_num
  rw [hb]
  intro hp
  have he := mem_singleton.mp hp
  have hprobe : (if sign then (1:ℤ) else -2) ∈ paddingFace false sign := by
    cases sign <;> decide +kernel
  rw [he] at hprobe
  cases sign
  · simp at hprobe
  · have htwo : (2:ℤ) ∈ paddingFace false true := by decide +kernel
    have h1 : (1:ℤ) ∈ ({-1,(n:ℤ)} : Facet) := by simpa using hprobe
    have h2 : (2:ℤ) ∈ ({-1,(n:ℤ)} : Facet) := he ▸ htwo
    simp at h1 h2
    omega

/-- The three relevant low-dimensional balls have the same links after padding. -/
theorem pad_ball_one {n : ℕ} {i : ℤ} (hn : 2 ≤ n) (hi : -1 ≤ i) (hi' : i ≤ 1) :
    PadRel (ballFacets 3 (n+2) (i+1)) (ballFacets 1 n i) := by
  intro sign
  have hW : CardCap (paddingFace true sign).card (ballFacets 3 (n+2) (i+1)) := by
    rw [padding_wide_card]; exact (cap_ambient (n+2)).2 3 _
  have hN : CardCap (paddingFace false sign).card (ballFacets 1 n i) := by
    rw [padding_narrow_card]; exact (cap_ambient n).2 1 _
  rw [link_at_card_cap hW, link_at_card_cap hN]
  have hcases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [ite_eq_right (wide_ball01_lacks sign hn (by norm_num) (by norm_num)),
      ballFacets_eq, ite_eq_left (by decide : (-1:ℤ) < 0), ite_eq_right (notMem_empty _)]
    rfl
  · rw [ite_eq_right (wide_ball01_lacks sign hn (by norm_num) (by norm_num)),
      ite_eq_right (narrow_ball0_lacks sign n)]
    rfl
  · have hp : paddingFace true sign ∈ ballFacets 3 (n+2) (1+1) := by
      rw [ballFacets_eq, ite_eq_right (by decide : ¬((1:ℤ)+1<0)),
        ite_eq_left (by decide : 3%2=1 ∧ (1+1:ℤ)=((3+1)/2:ℕ))]
      exact mem_sdiff.mpr ⟨wide_mem_delta sign hn, wide_ball01_lacks sign hn (by decide) (by decide)⟩
    have hq : paddingFace false sign ∈ ballFacets 1 n 1 := by
      rw [ballFacets_eq, ite_eq_right (by decide : ¬((1:ℤ)<0)),
        ite_eq_left (by decide : 1%2=1 ∧ (1:ℤ)=((1+1)/2:ℕ))]
      exact mem_sdiff.mpr ⟨narrow_mem_delta sign hn, narrow_ball0_lacks sign n⟩
    rw [ite_eq_left hp, ite_eq_left hq]
    rfl

/-- At the initial parameter, the padding link deletes the two additional signed axes. -/
theorem pad_cross_base (d : ℕ) (hd : 1 ≤ d) :
    PadRel (signedFacets 1 (d+3)) (signedFacets 1 (d+1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      intro sign
      cases sign <;> decide +kernel
    have hPrev := ih (by omega)
    have hn : 0 < 1+(d+1) := by omega
    have ha : 2 < (((1+(d+1):ℕ):ℤ)).natAbs := by simp; omega
    have hb : 2 < (-((1+(d+1):ℕ):ℤ)).natAbs := by simpa only [Int.natAbs_neg] using ha
    have he : padShift ((1+(d+1):ℕ):ℤ) = ((1+(d+3):ℕ):ℤ) := by
      rw [padShift_nat hn]
      omega
    have hneg : padShift (-((1+(d+1):ℕ):ℤ)) = -((1+(d+3):ℕ):ℤ) := by
      rw [padShift_neg, he]
    change PadRel (signedFacets 1 (d+3).succ) (signedFacets 1 (d+1).succ)
    rw [signedFacets.eq_2 1 (d+3), signedFacets.eq_2 1 (d+1)]
    exact pad_union (he ▸ pad_cone hPrev ha) (hneg ▸ pad_cone hPrev hb)

#print axioms pad_cycle_base
#print axioms pad_ball_one
#print axioms pad_cross_base

end KiwiLean.Wave14_4
