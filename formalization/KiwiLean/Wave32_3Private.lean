module

public import KiwiLean.Wave32_3CountingDefs
public import KiwiLean.Wave32_3Padding

/-! Local collision constraints for columns supported on private rows. -/
public section
namespace KiwiLean.Wave32_3
open Finset
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Supp" => incidenceSupport
local notation "W" => columnsOfWeight
local notation "Priv" => privateRows

private theorem private_exists {L : Finset (Finset α)} {l : Finset α} (hl : l∈Priv L) :
    ∃ x : α, Supp L x={l} :=
  (mem_filter.mp hl).2

private def leafColumn (L : Finset (Finset α)) (x₀ : α) (l : Finset α) : α :=
  if h : l∈Priv L then (private_exists h).choose else x₀

private theorem leaf_support (L : Finset (Finset α)) (x₀ : α) {l : Finset α}
    (hl : l∈Priv L) : Supp L (leafColumn L x₀ l) = {l} := by
  rw [leafColumn,dite_eq_left hl]
  exact (private_exists hl).choose_spec

private theorem leaf_image_card (L : Finset (Finset α)) (x₀ : α) (D : Finset (Finset α))
    (hD : D⊆Priv L) : (D.image (leafColumn L x₀)).card = D.card := by
  apply card_image_of_injOn
  intro a ha b hb h
  have e : ({a}:Finset (Finset α))={b} := by
    rw [← leaf_support L x₀ (hD ha),← leaf_support L x₀ (hD hb),h]
  simpa using e

private theorem not_mem_leaf_image (L : Finset (Finset α)) (x₀ : α)
    (D : Finset (Finset α)) (hD : D⊆Priv L) {x : α} (hx : 2≤(Supp L x).card) :
    x∉D.image (leafColumn L x₀) := by
  intro h
  obtain ⟨l,hl,e⟩ := mem_image.mp h
  rw [← e,leaf_support L x₀ (hD hl),card_singleton] at hx
  omega

private theorem leaf_image_inter_card (L : Finset (Finset α)) (x₀ : α)
    (D : Finset (Finset α)) (hD : D⊆Priv L) {l : Finset α} (hl : l∈L) :
    (D.image (leafColumn L x₀) ∩ l).card = if l∈D then 1 else 0 := by
  have he (x : α) : x∈D.image (leafColumn L x₀) ∩ l ↔ l∈D ∧ leafColumn L x₀ l=x := by
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
      have hh : l∈Supp L (leafColumn L x₀ q) := mem_filter.mpr ⟨hl,(mem_inter.mp hx).2⟩
      rw [leaf_support L x₀ (hD hq),mem_singleton] at hh
      subst q
      exact ⟨hq,rfl⟩
    · rintro ⟨h,rfl⟩
      refine mem_inter.mpr ⟨mem_image_of_mem _ h,?_⟩
      have hz : l∈Supp L (leafColumn L x₀ l) := by rw [leaf_support L x₀ (hD h)]; simp
      exact (mem_filter.mp hz).2
  by_cases h : l∈D
  · have eq : D.image (leafColumn L x₀) ∩ l = {leafColumn L x₀ l} := by
      ext x
      simp only [he,h,true_and,mem_singleton]
      exact eq_comm
    rw [eq,card_singleton,ite_eq_left h]
  · have eq : D.image (leafColumn L x₀) ∩ l = ∅ := by
      ext x
      simp [he,h]
    rw [eq,card_empty,ite_eq_right h]

private theorem insert_leaf_row_count (L : Finset (Finset α)) (x₀ : α)
    (D : Finset (Finset α)) (hD : D⊆Priv L) {x : α} (hx : 2≤(Supp L x).card)
    {l : Finset α} (hl : l∈L) :
    ((insert x (D.image (leafColumn L x₀))) ∩ l).card =
      (if l∈Supp L x then 1 else 0)+(if l∈D then 1 else 0) := by
  have hn := not_mem_leaf_image L x₀ D hD hx
  have hs : l∈Supp L x ↔ x∈l := by simp [incidenceSupport,hl]
  by_cases h : x∈l
  · rw [insert_inter_of_mem h,card_insert_of_notMem (fun e => hn (mem_inter.mp e).1),
      leaf_image_inter_card L x₀ _ hD hl,ite_eq_left (hs.mpr h)]
    omega
  · rw [insert_inter_of_notMem h,leaf_image_inter_card L x₀ _ hD hl,ite_eq_right (mt hs.mp h)]
    simp

/-- Two distinct equally sized non-singleton supports wholly on private rows
must differ in at least three places on each side. Otherwise private columns
for the differences pad the two supports to the same short column sum. -/
private theorem short_private_difference (L : Finset (Finset α)) (h : Resolves L)
    (hn : 6≤Fintype.card α) (x y : α) (hx : 2≤(Supp L x).card)
    (he : (Supp L x).card=(Supp L y).card)
    (hxA : Supp L x⊆Priv L) (hyA : Supp L y⊆Priv L)
    (hd : (Supp L x \ Supp L y).card≤2) : x=y := by
  let DX := Supp L x \ Supp L y
  let DY := Supp L y \ Supp L x
  have hDX : DX⊆Priv L := sdiff_subset.trans hxA
  have hDY : DY⊆Priv L := sdiff_subset.trans hyA
  have hsame : DX.card=DY.card := by
    dsimp only [DX,DY]
    rw [card_sdiff,card_sdiff,inter_comm (Supp L y),he]
  have hy : 2≤(Supp L y).card := he ▸ hx
  let X := insert x (DY.image (leafColumn L x))
  let Y := insert y (DX.image (leafColumn L x))
  have hcardX : X.card=DY.card+1 := by
    dsimp only [X]
    rw [card_insert_of_notMem (not_mem_leaf_image L x _ hDY hx),leaf_image_card L x _ hDY]
  have hcardY : Y.card=DX.card+1 := by
    dsimp only [Y]
    rw [card_insert_of_notMem (not_mem_leaf_image L x _ hDX hy),leaf_image_card L x _ hDX]
  have hXY : X=Y := by
    apply resolves_small (A := X) (B := Y) h hn
    · exact hcardX.trans ((congrArg (· + 1) hsame).symm.trans hcardY.symm)
    · have hDY2 : DY.card≤2 := hsame ▸ (show DX.card≤2 from hd)
      exact hcardX.le.trans (Nat.succ_le_succ hDY2)
    · intro l hl
      dsimp only [X,Y]
      rw [insert_leaf_row_count L x _ hDY hx hl,insert_leaf_row_count L x _ hDX hy hl]
      simp only [DX,DY,mem_sdiff]
      by_cases hlx : l∈Supp L x <;> by_cases hly : l∈Supp L y <;> simp [hlx,hly]
  have hmem : x∈Y := hXY ▸ (mem_insert_self x _ : x∈X)
  exact (mem_insert.mp hmem).resolve_right (not_mem_leaf_image L x _ hDX hx)

/-- There is at most one weight-two column supported on private rows. -/
theorem internal_le_one_of_resolves {L : Finset (Finset α)} (h : Resolves L)
    (hn : 6≤Fintype.card α) : (internalTwo L).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxw,hxA⟩ := mem_filter.mp hx
  obtain ⟨hyw,hyA⟩ := mem_filter.mp hy
  have hx2 : (Supp L x).card=2 := (mem_filter.mp hxw).2
  have hy2 : (Supp L y).card=2 := (mem_filter.mp hyw).2
  have hc : (Supp L x \ Supp L y).card≤2 := hx2 ▸ card_le_card sdiff_subset
  exact short_private_difference L h hn x y hx2.ge (hx2.trans hy2.symm) hxA hyA hc

/-- The exceptional heavy column supports are pairwise disjoint. -/
theorem exceptional_disjoint_of_resolves {L : Finset (Finset α)} (h : Resolves L)
    (hn : 6≤Fintype.card α) :
    ((exceptionalThree L : Finset α) : Set α).PairwiseDisjoint (incidenceSupport L) := by
  intro x hx y hy hxy
  obtain ⟨hxw,hxA⟩ := mem_filter.mp hx
  obtain ⟨hyw,hyA⟩ := mem_filter.mp hy
  have hx3 : (Supp L x).card=3 := (mem_filter.mp hxw).2
  have hy3 : (Supp L y).card=3 := (mem_filter.mp hyw).2
  apply disjoint_left.mpr
  intro l hlx hly
  have hi : 0<(Supp L x ∩ Supp L y).card := card_pos.mpr ⟨l,mem_inter.mpr ⟨hlx,hly⟩⟩
  have hc : (Supp L x \ Supp L y).card≤2 := by rw [card_sdiff,hx3,inter_comm (Supp L y)]; omega
  exact hxy (short_private_difference L h hn x y (le_trans (by decide : 2≤3) hx3.ge) (hx3.trans hy3.symm) hxA hyA hc)

/-- A private internal edge rules out a zero column. -/
theorem no_zero_of_internal_of_resolves {L : Finset (Finset α)} (h : Resolves L)
    (hn : 6≤Fintype.card α) (he : (internalTwo L).Nonempty) : (W L 0).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x,hx⟩ := he
  obtain ⟨hw,hA⟩ := mem_filter.mp hx
  have hx2 : (Supp L x).card=2 := (mem_filter.mp hw).2
  have hz0 : (Supp L z).card=0 := (mem_filter.mp hz).2
  have hz' : Supp L z=∅ := card_eq_zero.mp hz0
  have hne : x≠z := fun h => by rw [h,hz0] at hx2; omega
  let B := (Supp L x).image (leafColumn L x)
  have hc : B.card=2 := (leaf_image_card L x _ hA).trans hx2
  have hXY : ({x,z}:Finset α)=B := by
    apply resolves_small h hn (by rw [card_pair hne,hc]) (by rw [card_pair hne]; decide)
    intro l hl
    have hnz : z∉l := fun hf => by
      have hh : l∈Supp L z := mem_filter.mpr ⟨hl,hf⟩
      simp [hz'] at hh
    dsimp only [B]
    rw [leaf_image_inter_card L x _ hA hl]
    have hs : l∈Supp L x ↔ x∈l := by simp [incidenceSupport,hl]
    by_cases hxl : x∈l
    · rw [insert_inter_of_mem hxl,singleton_inter_of_notMem hnz,ite_eq_left (hs.mpr hxl)]
      simp
    · rw [insert_inter_of_notMem hxl,singleton_inter_of_notMem hnz,ite_eq_right (mt hs.mp hxl),
        card_empty]
  have hmem : x∈B := hXY ▸ (mem_insert_self x {z} : x∈({x,z}:Finset α))
  exact not_mem_leaf_image L x _ hA hx2.ge hmem

#print axioms internal_le_one_of_resolves
#print axioms exceptional_disjoint_of_resolves
#print axioms no_zero_of_internal_of_resolves

end
end KiwiLean.Wave32_3
