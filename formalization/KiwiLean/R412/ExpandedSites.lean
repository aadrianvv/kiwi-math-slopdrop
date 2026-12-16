import KiwiLean.R412.AnchorChain

/-!
# R412: the greedy expansion supplies the profile-count inputs

The anchors actually used in the profiles form the subtype selected
by the scan and the expansion by fifty indices. Both endpoints are
present and the density proof can use this net without a separate
primary-packing assumption.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold.Chain

variable {X : Type*} {n : ℕ} {D ε : ℝ} (C : Chain X n D)

theorem index_sep {i j : Fin (n+1)} (hne : i ≠ j) : 1 ≤ |(i.val:ℝ)-j.val| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    rw [abs_sub_comm]
    exact (by linarith : 1 ≤ (j.val:ℝ)-i.val).trans (le_abs_self _)
  · have hh : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    exact (by linarith : 1 ≤ (i.val:ℝ)-j.val).trans (le_abs_self _)

theorem first_owner (he : 0 < ε) : (0 : Fin (n+1)) ∈ C.owners ε := by
  obtain ⟨j,hj,h0,_⟩ := (primaries_spec C.metric C.site he).2 0
  rw [le_antisymm h0 (Fin.zero_le _)] at hj
  exact mem_insert_of_mem hj

def restricted (ε : ℝ) : RawNet X (C.selected ε) where
  value j := C.raw.value j.val
  left := C.raw.left
  right := C.raw.right
  norm := C.raw.norm
  norm_ge := C.raw.norm_ge
  lo j := C.raw.lo j.val
  hi j := C.raw.hi j.val

def endSite (ε : ℝ) : C.selected ε :=
  ⟨Fin.last n,C.owner_selected (mem_insert_self ..)⟩

def firstSite (he : 0 < ε) : C.selected ε :=
  ⟨0,C.owner_selected (C.first_owner he)⟩

def expanded (he : 0 < ε) : AnchorOrder (C.restricted ε) D ε where
  ρ := C.ρ
  site j := C.site j.val
  metric := C.metric
  unit_pos := C.unit_pos
  scale_pos := he
  spacing := by
    rcases C.gaps with h|h
    · left
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
    · right
      intro i j hne
      have hh := index_sep (i := i.val) (j := j.val) (fun h => hne (Subtype.ext h))
      exact (le_mul_of_one_le_right (by linarith [C.unit_pos] : 0 ≤ 32*D) hh).trans
        (C.abs_span h i.val j.val).1
  ordered := C.ordered
  signed_left j := C.signed_left j.val
  signed_right j := C.signed_right j.val
  increasing j := C.increasing j.val
  primary := univ.filter fun i => i.val ∈ primaries C.metric C.site ε
  terminal := C.endSite ε
  separated := by
    intro i hi j hj hne
    exact (primaries_spec C.metric C.site he).1 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      (fun h => hne (Subtype.ext h))
  expanded := by
    intro j
    obtain ⟨i,hi,hh⟩ := (mem_filter.mp j.property).2
    let k : C.selected ε := ⟨i,C.owner_selected hi⟩
    refine ⟨k,?_,?_⟩
    · let : DecidableEq ↥(C.selected ε) := Classical.typeDecidableEq _
      rcases mem_insert.mp hi with hi|hi
      · exact mem_insert.mpr (Or.inl (Subtype.ext hi))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · have h := (C.abs_span (L := 0) (fun d => (C.steps d).1) j.val i).2
      exact h.trans ((mul_le_mul_of_nonneg_left hh (by linarith [C.unit_pos] : 0 ≤ 64*D)).trans
        (le_of_eq (by ring)))

end KiwiLean.R412.Threshold.Chain
