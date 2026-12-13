import KiwiLean.P6c.NestedMax
import KiwiLean.P6c.SparseSwap

/-! Exact joint laws for prescribed positions in disjoint blocks of a
uniform total order. In particular a mixed-orientation star fixes the
center's position just as a one-sided star does. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def blockPosition (e : RankOrder V) (s : Finset V) (a : V) :=
  (s.filter (fun v ↦ e v < e a)).card

omit [DecidableEq V] in
private theorem position_lt_card (e : RankOrder V) {s : Finset V} {a : V} (ha : a ∈ s) :
    blockPosition e s a < s.card := by
  apply Finset.card_lt_card
  have H := Finset.filter_subset (fun v ↦ e v < e a) s
  apply H.ssubset_of_ne
  intro h
  have h' := Finset.mem_filter.mp (h.symm ▸ ha)
  exact lt_irrefl _ h'.2

omit [DecidableEq V] in
private theorem position_strict_of_rank_lt (e : RankOrder V) {s : Finset V}
    {a b : V} (ha : a ∈ s) (h : e a < e b) :
    blockPosition e s a < blockPosition e s b := by
  apply Finset.card_lt_card
  have H : s.filter (fun v ↦ e v < e a) ⊆ s.filter (fun v ↦ e v < e b) := by
    intro z hz
    obtain ⟨hz',hza⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz',hza.trans h⟩
  apply H.ssubset_of_ne
  intro hh
  have hm : a ∈ s.filter (fun v ↦ e v < e b) := Finset.mem_filter.mpr ⟨ha,h⟩
  rw [← hh] at hm
  exact lt_irrefl _ (Finset.mem_filter.mp hm).2

private def positionEquiv (e : RankOrder V) (s : Finset V) : (↥s) ≃ Fin s.card := by
  let f (z : ↥s) : Fin s.card := ⟨blockPosition e s z.val,position_lt_card e z.property⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply e.injective
    rcases lt_trichotomy (e a.val) (e b.val) with hm | hm | hm
    · exact False.elim ((position_strict_of_rank_lt e a.property hm).ne (congrArg Fin.val h))
    · exact hm
    · exact False.elim ((position_strict_of_rank_lt e b.property hm).ne (congrArg Fin.val h.symm))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simp⟩)

omit [DecidableEq V] in
private theorem position_exists_unique (e : RankOrder V) (s : Finset V) (k : Fin s.card) :
    ∃! a : ↥s, blockPosition e s a.val = k.val := by
  let J := positionEquiv e s
  refine ⟨J.symm k,congrArg Fin.val (J.apply_symm_apply k),?_⟩
  intro a ha
  exact J.injective ((Fin.ext ha).trans (J.apply_symm_apply k).symm)

omit [Fintype V] in
private theorem swap_mem_iff {s : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (z : V) : Equiv.swap x y z ∈ s ↔ z ∈ s := by
  by_cases hzx : z=x
  · subst z
    simp [hx,hy]
  · by_cases hzy : z=y
    · subst z
      simp [hx,hy]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem blockPosition_move (e : RankOrder V) {s : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) :
    blockPosition (rearrangeRanks e x y) s y = blockPosition e s x := by
  let Sw := Equiv.swap x y
  let S := s.filter (fun v ↦ (rearrangeRanks e x y) v < (rearrangeRanks e x y) y)
  let T := s.filter (fun v ↦ e v < e x)
  have he (v : V) : v ∈ S ↔ Sw v ∈ T := by
    change v ∈ s.filter _ ↔ Sw v ∈ s.filter _
    rw [Finset.mem_filter,Finset.mem_filter,swap_mem_iff hx hy]
    change (v ∈ s ∧ e (Sw v) < e (Sw y)) ↔ _
    simp [Sw]
  let J : (↥S) ≃ (↥T) := Sw.subtypeEquiv he
  change S.card = T.card
  simpa only [Fintype.card_coe] using Fintype.card_congr J

private theorem rearrange_twice (e : RankOrder V) (x y : V) :
    rearrangeRanks (rearrangeRanks e x y) x y = e := by
  ext u
  simp [rearrangeRanks]

/-- After imposing any constraint invariant under swaps anchored in a block,
prescribing the position of its distinguished point divides the count by the
block size. -/
theorem rankPosition_factor {s : Finset V} {x : V} (hx : x ∈ s)
    (k : Fin s.card) (P : RankOrder V → Prop)
    (hP : ∀ e y, y ∈ s → P e → P (rearrangeRanks e x y)) :
    s.card * Nat.card {e : RankOrder V // blockPosition e s x = k.val ∧ P e} =
      Nat.card {e : RankOrder V // P e} := by
  classical
  let L := {e : RankOrder V // blockPosition e s x = k.val ∧ P e}
  let R := {e : RankOrder V // P e}
  let f (z : Prod (↥s) L) : R :=
    ⟨rearrangeRanks z.2.val x z.1.val,hP _ _ z.1.property z.2.property.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a,e⟩ ⟨b,g⟩ h
    have H : rearrangeRanks e.val x a.val = rearrangeRanks g.val x b.val := congrArg Subtype.val h
    have ha := (blockPosition_move e.val hx a.property).trans e.property.1
    have hb := (blockPosition_move g.val hx b.property).trans g.property.1
    rw [H] at ha
    obtain ⟨v,_,hv⟩ := position_exists_unique (rearrangeRanks g.val x b.val) s k
    have heq : a=b := (hv a ha).trans (hv b hb).symm
    subst b
    have HH := congrArg (fun q ↦ rearrangeRanks q x a.val) H
    rw [rearrange_twice,rearrange_twice] at HH
    exact Prod.ext rfl (Subtype.ext HH)
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨y,hy,_⟩ := position_exists_unique w.val s k
    have hp : P (rearrangeRanks w.val x y.val) := hP _ _ y.property w.property
    have hk : blockPosition (rearrangeRanks w.val x y.val) s x = k.val := by
      have H := (blockPosition_move w.val y.property hx).trans hy
      simpa [rearrangeRanks,Equiv.swap_comm y.val x] using H
    exact ⟨(y,⟨_,hk,hp⟩),Subtype.ext (rearrange_twice w.val x y.val)⟩
  have H := Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at H

#print axioms rankPosition_factor

structure BlockPositionRequest (V : Type) where
  block : Finset V
  pivot : V
  pivot_mem : pivot ∈ block
  position : Fin block.card

def blockPositionRankings (L : List (BlockPositionRequest V)) :=
  {e : RankOrder V // ∀ q ∈ L, blockPosition e q.block q.pivot = q.position.val}

private theorem position_of_disjoint_swap (e : RankOrder V) {s t : Finset V} {x y z : V}
    (h : Disjoint s t) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ t) :
    blockPosition (rearrangeRanks e x y) t z = blockPosition e t z := by
  have H (v : V) (hv : v ∈ t) : (rearrangeRanks e x y) v = e v := by
    change e (Equiv.swap x y v) = e v
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact fun he ↦ Finset.disjoint_left.mp h (he ▸ hx) hv
    · exact fun he ↦ Finset.disjoint_left.mp h (he ▸ hy) hv
  unfold blockPosition
  congr 1
  apply Finset.filter_congr
  intro v hv
  rw [H v hv,H z hz]

/-- Every prescribed tuple of within-block positions has exactly the same
size for pairwise-disjoint blocks. The corresponding probability is the
product of the reciprocal block sizes. -/
theorem disjoint_blockPositions_count (L : List (BlockPositionRequest V))
    (hdis : L.Pairwise (fun a b ↦ Disjoint a.block b.block)) :
    (L.map (fun q ↦ q.block.card)).prod * Nat.card (blockPositionRankings L) =
      (Fintype.card V).factorial := by
  classical
  induction L with
  | nil =>
    let J : blockPositionRankings ([] : List (BlockPositionRequest V)) ≃ RankOrder V :=
      { toFun := Subtype.val, invFun := fun e ↦ ⟨e,by simp⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    simpa only [List.map_nil,List.prod_nil,one_mul,Nat.card_congr J,Nat.card_eq_fintype_card]
      using Fintype.card_equiv (Fintype.equivFin V)
  | cons a L ih =>
    obtain ⟨hall,hrest⟩ := List.pairwise_cons.mp hdis
    let P (e : RankOrder V) := ∀ q ∈ L, blockPosition e q.block q.pivot = q.position.val
    have H (e : RankOrder V) (y : V) (hy : y ∈ a.block) (he : P e) :
        P (rearrangeRanks e a.pivot y) := by
      intro q hq
      rw [position_of_disjoint_swap e (hall q hq) a.pivot_mem hy q.pivot_mem]
      exact he q hq
    have hf := rankPosition_factor a.pivot_mem a.position P H
    let J : blockPositionRankings (a::L) ≃
        {e : RankOrder V // blockPosition e a.block a.pivot = a.position.val ∧ P e} :=
      { toFun := fun e ↦ ⟨e.val,e.property a (by simp),
          fun q hq ↦ e.property q (List.mem_cons_of_mem _ hq)⟩
        invFun := fun e ↦ ⟨e.val,by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact e.property.1
          · exact e.property.2 q hq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [List.map_cons,List.prod_cons,mul_right_comm,Nat.card_congr J,hf,mul_comm]
    exact ih hrest

/-- If every point of the block except its pivot is assigned a comparison
with that pivot, every ranking respecting those comparisons fixes the
pivot's position to the number of lower neighbors. -/
theorem star_comparisons_fix_position
    (e : RankOrder V) {s lower : Finset V} {pivot : V}
    (hsub : lower ⊆ s)
    (hdown : ∀ v ∈ lower, e v < e pivot)
    (hup : ∀ v ∈ s, v ∉ lower → v ≠ pivot → e pivot < e v) :
    blockPosition e s pivot = lower.card := by
  unfold blockPosition
  congr 1
  ext v
  rw [Finset.mem_filter]
  constructor
  · intro ⟨hv,hr⟩
    by_contra hb
    have hp : v ≠ pivot := hr.ne ∘ congrArg e
    exact lt_asymm hr (hup v hv hb hp)
  · intro hv
    exact ⟨hsub hv,hdown v hv⟩

#print axioms disjoint_blockPositions_count
#print axioms star_comparisons_fix_position

/-- A vertex and a selected block of its comparable neighbors, oriented
as in the original order; extra comparisons inside the block are allowed. -/
structure PosetStarRequest (V : Type) [PartialOrder V] where
  members : Finset V
  pivot : V
  pivot_mem : pivot ∈ members
  lower : Finset V
  lower_subset : lower ⊆ members
  lower_lt : ∀ z ∈ lower, z < pivot
  upper_gt : ∀ z ∈ members, z ∉ lower → z ≠ pivot → pivot < z

variable [PartialOrder V]

private def PosetStarRequest.toBlock (S : PosetStarRequest V) : BlockPositionRequest V where
  block := S.members
  pivot := S.pivot
  pivot_mem := S.pivot_mem
  position := ⟨S.lower.card,by
    apply Finset.card_lt_card
    apply S.lower_subset.ssubset_of_ne
    intro he
    exact lt_irrefl _ (S.lower_lt S.pivot (he.symm ▸ S.pivot_mem))⟩

/-- Select any family of vertex-disjoint stars from a poset's comparability
graph. Each star contributes its full block size as a multiplicative
denominator in the exact upper bound on the number of linear extensions. -/
theorem poset_star_pack_bound (L : List (PosetStarRequest V))
    (hdis : L.Pairwise (fun a b ↦ Disjoint a.members b.members)) :
    ((L.map (fun q ↦ q.members.card)).prod) * KiwiLean.P6a.extensions V ≤
      (Fintype.card V).factorial := by
  let Q := L.map PosetStarRequest.toBlock
  have Hdis : Q.Pairwise (fun a b ↦ Disjoint a.block b.block) := by
    exact List.pairwise_map.mpr hdis
  have H := disjoint_blockPositions_count Q Hdis
  change _ * Nat.card (blockPositionRankings Q) = _ at H
  have hp : (Q.map (fun q ↦ q.block.card)).prod = (L.map (fun q ↦ q.members.card)).prod := by
    simp [Q,List.map_map,Function.comp_def,PosetStarRequest.toBlock]
  rw [hp] at H
  rw [← H,← rankExtension_card]
  apply Nat.mul_le_mul_left
  let f (e : {e : RankOrder V // StrictMono e}) : blockPositionRankings Q :=
    ⟨e.val,by
      intro q hq
      obtain ⟨S,_,rfl⟩ := List.mem_map.mp hq
      exact star_comparisons_fix_position e.val S.lower_subset
        (fun z hz ↦ e.property (S.lower_lt z hz))
        (fun z hz hn hp ↦ e.property (S.upper_gt z hz hn hp))⟩
  let _ : Finite (blockPositionRankings Q) := by unfold blockPositionRankings; infer_instance
  exact Nat.card_le_card_of_injective f (fun _ _ h ↦
    Subtype.ext (congrArg (fun q : blockPositionRankings Q ↦ q.val) h))

#print axioms poset_star_pack_bound
end
end KiwiLean.P6c
