import KiwiLean.P6b.TwoPartMasks
import KiwiLean.P6b.TwoPartCuts

/-! Any nonempty segment can be used, even if several isolates have
incomparable segments in both chains. No case split by their number is
needed. The forced prefix or suffix has positive length below N. -/
namespace KiwiLean.P6b.TwoPart
open Finset
open scoped Classical
noncomputable section

def forced (b : Bool) (B S : Finset ℕ) : Prop :=
  if b then B ⊆ S else Disjoint B S

theorem forced_unique {B S : Finset ℕ} (hB : B.Nonempty)
    {b c : Bool} (hb : forced b B S) (hc : forced c B S) : b = c := by
  obtain ⟨x,hx⟩ := hB
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp (show Disjoint B S from hb) hx
      ((show B ⊆ S from hc) hx)).elim
  · exact (disjoint_left.mp (show Disjoint B S from hc) hx
      ((show B ⊆ S from hb) hx)).elim
  · rfl

variable {V : Type} [PartialOrder V] {m j q D : ℕ}

def segment (e : Core m j ⊕ Fin q ≃ V) (i : Fin q) (b : Bool) : Finset (Core m j) :=
  univ.filter (fun x ↦ owner x = b ∧ ¬baseMap e x < returned e i ∧ ¬returned e i < baseMap e x)

def block (e : Core m j ⊕ Fin q ≃ V) (i : Fin q) (r : ℕ) : Finset ℕ :=
  if Early e i then range r else Ico (m+j-r) (m+j)

def location (e : Core m j ⊕ Fin q ≃ V) (i : Fin q) (r : ℕ) : ℕ :=
  if Early e i then r else m+j-r

theorem block_bounds (e : Core m j ⊕ Fin q ≃ V) (i : Fin q) {r : ℕ} (hr : r ≤ m+j) :
    block e i r ⊆ range (m+j) ∧ (block e i r).card = r := by
  unfold block
  split
  · exact ⟨range_mono hr,card_range _⟩
  · exact ⟨fun _ h ↦ mem_range.mpr (mem_Ico.mp h).2,by rw [Nat.card_Ico]; omega⟩

theorem owner_total (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    {x y : Core m j} (h : owner x = owner y) :
    baseMap e x ≤ baseMap e y ∨ baseMap e y ≤ baseMap e x := by
  rcases x with a|b <;> rcases y with c|d
  · exact (le_total a c).imp (fun he ↦ hc.left.monotone he) (fun he ↦ hc.left.monotone he)
  · exact (Bool.false_ne_true h).elim
  · exact (Bool.false_ne_true h.symm).elim
  · exact (le_total b d).imp (fun he ↦ hc.right.monotone he) (fun he ↦ hc.right.monotone he)

theorem forced_color {S B : Finset ℕ} {b : Bool}
    (h : S ∈ (range (m+j)).powersetCard j) (hf : forced b B S) (x : Core m j)
    (hx : ranks m j S x ∈ B) : owner x = b := by
  cases b
  · have hh := disjoint_left.mp (show Disjoint B S from hf) hx
    exact Bool.eq_false_iff.mpr (fun he ↦ hh ((ranks_mem h x).2.mpr he))
  · exact (ranks_mem h x).2.mp ((show B ⊆ S from hf) hx)

theorem segment_valid (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    (hs : Separated e) {S : Finset ℕ} (h : S ∈ (range (m+j)).powersetCard j)
    (ht : CoreOrder e (ranks m j S)) {i : Fin q} {b : Bool} {r : ℕ}
    (hr : r ≤ m+j) (hw : r ≤ (segment e i b).card)
    (hf : forced b (block e i r) S) :
    ValidCut e (ranks m j S) i (location e i r) := by
  have hn : Fintype.card (Core m j) = m+j := by simp [Core]
  unfold location
  unfold block at hf
  by_cases hi : Early e i
  · rw [ite_eq_left hi] at hf ⊢
    refine ⟨hr.trans_eq hn.symm,fun x hx ↦ (hi x hx).elim,?_⟩
    intro x hx
    by_contra! hxr
    have hc' := forced_color h hf x (mem_range.mpr hxr)
    have hsub : (segment e i b).image (ranks m j S) ⊆ range (ranks m j S x) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,_,hne⟩ := (mem_filter.mp hy).2
      have hxy : ¬baseMap e x ≤ baseMap e y := fun he ↦ hne (hx.trans_le he)
      have hyx := (owner_total e hc (hy.trans hc'.symm)).resolve_right hxy
      exact mem_range.mpr (ht.strict y x (lt_of_le_not_ge hyx hxy))
    have hh := card_le_card hsub
    rw [card_image_of_injective _ ht.inj,card_range] at hh
    omega
  · rw [ite_eq_right hi] at hf ⊢
    refine ⟨(Nat.sub_le _ _).trans_eq hn.symm,?_,fun x hx ↦ ((hs i).resolve_left hi x hx).elim⟩
    intro x hx
    by_contra! hxr
    have hc' := forced_color h hf x (mem_Ico.mpr ⟨hxr,(ranks_mem h x).1⟩)
    have hsub : (segment e i b).image (ranks m j S) ⊆ Ico (ranks m j S x + 1) (m+j) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,hne,_⟩ := (mem_filter.mp hy).2
      have hyx : ¬baseMap e y ≤ baseMap e x := fun he ↦ hne (he.trans_lt hx)
      have hxy := (owner_total e hc (hy.trans hc'.symm)).resolve_left hyx
      exact mem_Ico.mpr ⟨ht.strict x y (lt_of_le_not_ge hxy hyx),(ranks_mem h y).1⟩
    have hh := card_le_card hsub
    rw [card_image_of_injective _ ht.inj,Nat.card_Ico] at hh
    have hbnd := (ranks_mem h x).1
    omega

#print axioms forced_unique
#print axioms segment_valid
end
end KiwiLean.P6b.TwoPart
