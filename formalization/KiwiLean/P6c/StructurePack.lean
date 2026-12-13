import KiwiLean.P6c.BlockRanks
import Mathlib.Data.Nat.Sqrt

/-! A deterministic finite reduction for the linear Fishburn–Trotter regime. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [PartialOrder V]

def nbr (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y ↦ x < y ∨ y < x)

def edges (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p ↦ p.1 < p.2)

@[simp] theorem mem_nbr {S : Finset V} {x y : V} :
    y ∈ nbr S x ↔ y ∈ S ∧ (x < y ∨ y < x) := mem_filter

@[simp] theorem mem_edges {S : Finset V} {x y : V} :
    (x,y) ∈ edges S ↔ x ∈ S ∧ y ∈ S ∧ x < y := by
  simp [edges, and_assoc]

theorem nbr_mono {S T : Finset V} (h : S ⊆ T) (x : V) : nbr S x ⊆ nbr T x := by
  intro y hy
  obtain ⟨hy,hxy⟩ := mem_nbr.mp hy
  exact mem_nbr.mpr ⟨h hy,hxy⟩

theorem edges_univ [Fintype V] :
    (edges (univ : Finset V)).card = comparisonCount V := by
  unfold comparisonCount
  rw [Fintype.card_subtype]
  simp [edges]

theorem edges_card (S : Finset V) :
    (edges S).card = comparisonCount ↥S := by
  let f : ↥(edges S) ≃ ↥(edges (univ : Finset ↥S)) :=
    { toFun := fun p ↦
        ⟨(⟨p.val.1,(mem_edges.mp p.property).1⟩,
          ⟨p.val.2,(mem_edges.mp p.property).2.1⟩),
          mem_edges.mpr ⟨mem_univ _,mem_univ _,(mem_edges.mp p.property).2.2⟩⟩
      invFun := fun p ↦ ⟨(p.val.1.val,p.val.2.val),
        mem_edges.mpr ⟨p.val.1.property,p.val.2.property,(mem_edges.mp p.property).2.2⟩⟩
      left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,h⟩; rfl }
  rw [← edges_univ]
  simpa only [Fintype.card_coe] using Fintype.card_congr f

/-- A family with disjoint supports inside R, charging at least w. -/
def HasPack (R : Finset V) (w : ℕ) : Prop :=
  ∃ L : List (PosetStarRequest V),
    L.Pairwise (fun a b ↦ Disjoint a.members b.members) ∧
    (∀ a ∈ L, a.members ⊆ R) ∧
    w ≤ (L.map (fun q ↦ q.members.card)).prod

theorem emptyPack : HasPack (∅ : Finset V) 1 :=
  ⟨[],by simp⟩

variable [DecidableEq V]

/-- Add one star, with both orientations allowed. -/
theorem addStar {S R T : Finset V} {w : ℕ} {x : V}
    (hR : HasPack R w) (hT : T ⊆ nbr S x) (hD : Disjoint (insert x T) R) :
    HasPack (insert x T ∪ R) ((T.card+1)*w) := by
  have hn : x ∉ T := by
    intro hx
    simpa using (mem_nbr.mp (hT hx)).2
  let A : PosetStarRequest V :=
    { members := insert x T
      pivot := x
      pivot_mem := mem_insert_self _ _
      lower := T.filter (fun y ↦ y < x)
      lower_subset := fun _ h ↦ mem_insert_of_mem (mem_filter.mp h).1
      lower_lt := fun _ h ↦ (mem_filter.mp h).2
      upper_gt := by
        intro z hz hlow hzx
        have hzt := (mem_insert.mp hz).resolve_left hzx
        exact (mem_nbr.mp (hT hzt)).2.resolve_right
          (fun h ↦ hlow (mem_filter.mpr ⟨hzt,h⟩)) }
  obtain ⟨L,hL,hsub,hprod⟩ := hR
  refine ⟨A::L,List.pairwise_cons.mpr ⟨?_,hL⟩,?_,?_⟩
  · intro a ha
    exact hD.mono_right (hsub a ha)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact subset_union_left
    · exact (hsub a ha).trans subset_union_right
  · rw [List.map_cons,List.prod_cons]
    have hcard : A.members.card = T.card + 1 := card_insert_of_notMem hn
    rw [hcard]
    exact Nat.mul_le_mul_left _ hprod

/-- Delete any set of vertices; count each deleted edge with one endpoint
and its opposite neighbor. This works even if H is not a subset of S. -/
theorem edges_drop (S H : Finset V) {d : ℕ}
    (hd : ∀ x ∈ H, (nbr S x).card ≤ d) :
    (edges S).card ≤ (edges (S \ H)).card + H.card*d := by
  let pieces (x : V) := (nbr S x).image (fun y ↦ if x < y then (x,y) else (y,x))
  have hs : edges S ⊆ edges (S \ H) ∪ H.biUnion pieces := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp h
    by_cases h₁ : x ∈ H
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨x,h₁,mem_image.mpr
        ⟨y,mem_nbr.mpr ⟨hy,Or.inl hxy⟩,ite_eq_left hxy⟩⟩
    by_cases h₂ : y ∈ H
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨y,h₂,mem_image.mpr
        ⟨x,mem_nbr.mpr ⟨hx,Or.inr hxy⟩,ite_eq_right hxy.not_gt⟩⟩
    exact mem_union_left _ (mem_edges.mpr
      ⟨mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩,hxy⟩)
  have he : (H.biUnion pieces).card ≤ H.card*d := by
    calc
      _ ≤ ∑ x ∈ H, (pieces x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ H, d := sum_le_sum (fun x hx ↦ card_image_le.trans (hd x hx))
      _ = _ := by simp
  exact (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add le_rfl he))

/-- If the maximum induced degree is at most d, each greedy matching
step removes at most 2d comparisons. The returned reserve has size ≤ 2k. -/
theorem matching (S : Finset V) (k d : ℕ)
    (hd : ∀ x ∈ S, (nbr S x).card ≤ d)
    (hE : 2*k*d < (edges S).card) :
    ∃ R ⊆ S, R.card ≤ 2*k ∧ HasPack R (2^k) := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp,by simpa using (emptyPack (V := V))⟩
  | succ k ih =>
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hE)
    obtain ⟨hx,hy,hlt⟩ := mem_edges.mp hxy
    let A : Finset V := {x,y}
    have hA : A ⊆ S := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (mem_singleton.mp hz).symm ▸ hy
    have hcard : A.card = 2 := by simp [A,hlt.ne]
    have hdrop := edges_drop S A (fun z hz ↦ hd z (hA hz))
    rw [hcard] at hdrop
    have hsmall : 2*k*d < (edges (S \ A)).card := by
      rw [show 2*(k+1)*d = 2*k*d + 2*d by ring] at hE
      omega
    obtain ⟨R,hR,hsize,hpack⟩ := ih (S \ A)
      (fun z hz ↦ (card_le_card (nbr_mono sdiff_subset z)).trans
        (hd z (mem_sdiff.mp hz).1)) hsmall
    have hdis : Disjoint A R := disjoint_left.mpr
      (fun _ hz hz' ↦ (mem_sdiff.mp (hR hz')).2 hz)
    have hT : ({y} : Finset V) ⊆ nbr S x := singleton_subset_iff.mpr
      (mem_nbr.mpr ⟨hy,Or.inl hlt⟩)
    refine ⟨A ∪ R,union_subset hA (hR.trans sdiff_subset),?_,?_⟩
    · have hle := card_union_le A R
      omega
    · rw [pow_succ']
      simpa only [card_singleton] using addStar hpack hT hdis

/-- Extend an arbitrary previously reserved packing by stars at all chosen
centers. In particular leaf witnesses can be frozen before center selection. -/
theorem centers_bound [Fintype V] (C R : Finset V) (k w : ℕ)
    (hR : HasPack R w) (hdis : Disjoint C R)
    (hdeg : ∀ x ∈ C, C.card*(k+1)+R.card ≤ (nbr univ x).card) :
    (k+1)^C.card * w * KiwiLean.P6a.extensions V ≤ (Fintype.card V).factorial := by
  induction C using Finset.induction_on generalizing R w with
  | empty =>
    obtain ⟨L,hL,_,hprod⟩ := hR
    simpa only [card_empty,pow_zero,one_mul] using
      (Nat.mul_le_mul_right (KiwiLean.P6a.extensions V) hprod).trans
        (poset_star_pack_bound L hL)
  | @insert x C hx ih =>
    have H := hdeg x (mem_insert_self _ _)
    rw [card_insert_of_notMem hx, Nat.succ_mul] at H
    have hle : k ≤ (nbr univ x \ (insert x C ∪ R)).card := by
      have ha := Finset.card_le_card_sdiff_add_card (s := nbr univ x) (t := insert x C ∪ R)
      have hb := card_union_le (insert x C) R
      rw [card_insert_of_notMem hx] at hb
      have hc : C.card ≤ C.card*(k+1) := by
        rw [Nat.mul_succ]
        omega
      omega
    obtain ⟨T,hT,hk⟩ := exists_subset_card_eq hle
    have hA : Disjoint (insert x T) R := by
      refine disjoint_left.mpr ?_
      intro z hz hzr
      rcases mem_insert.mp hz with rfl | hz
      · exact disjoint_left.mp hdis (mem_insert_self _ _) hzr
      · exact (mem_sdiff.mp (hT hz)).2 (mem_union_right _ hzr)
    have hB : Disjoint C (insert x T ∪ R) := by
      refine disjoint_left.mpr ?_
      intro z hz hzr
      rcases mem_union.mp hzr with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact hx hz
        · exact (mem_sdiff.mp (hT h)).2 (mem_union_left _ (mem_insert_of_mem hz))
      · exact disjoint_left.mp hdis (mem_insert_of_mem hz) h
    have hp := addStar hR (hT.trans sdiff_subset) hA
    rw [hk] at hp
    have hbound := ih _ _ hp hB (by
      intro z hz
      have hh := hdeg z (mem_insert_of_mem hz)
      rw [card_insert_of_notMem hx,Nat.succ_mul] at hh
      have hh' := card_union_le (insert x T) R
      have hh'' := card_insert_le x T
      omega)
    rw [card_insert_of_notMem hx,pow_succ,mul_assoc _ (k+1) w]
    exact hbound

#print axioms edges_card
#print axioms matching
#print axioms centers_bound

end
end KiwiLean.P6c.Structure
