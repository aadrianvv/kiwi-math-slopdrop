module

public import KiwiLean.Wave32_3Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Powerset

public section
namespace KiwiLean.Wave32_3
open Finset
variable {α : Type*} [DecidableEq α]

abbrev Triple (α : Type*) := {A : Finset α // A.card = 3}

@[expose] def johnsonTriples (α : Type*) [DecidableEq α] : SimpleGraph (Triple α) where
  Adj A B := (A.val ∩ B.val).card = 2
  symm := ⟨fun A B h => by rwa [inter_comm]⟩
  loopless := ⟨fun A h => by simp [A.property] at h⟩

private theorem swap_walk (A B : Triple α) :
    ∃ p : (johnsonTriples α).Walk A B, p.length = (A.val \ B.val).card := by
  classical
  by_cases he : A = B
  · subst B
    exact ⟨.nil,by simp⟩
  have hd : A.val \ B.val ≠ ∅ := fun h => he (Subtype.ext
    (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp h) (by simp [A.property,B.property])))
  have hds := card_sdiff_comm (show A.val.card = B.val.card by rw [A.property,B.property])
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hd
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.val \ A.val).card by
    rw [← hds]; exact card_pos.mpr ⟨x,hx⟩)
  obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
  obtain ⟨hyB,hyA⟩ := mem_sdiff.mp hy
  let C : Triple α := ⟨insert y (A.val.erase x), by
    rw [card_insert_of_notMem (fun hy => hyA (mem_of_mem_erase hy)),card_erase_of_mem hxA,A.property]⟩
  have hi : A.val ∩ C.val = A.val.erase x := by
    ext z
    change z ∈ A.val ∩ insert y (A.val.erase x) ↔ _
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  have adj : (johnsonTriples α).Adj A C := by
    change (A.val ∩ C.val).card = 2
    rw [hi,card_erase_of_mem hxA,A.property]
  have hs : C.val \ B.val = (A.val \ B.val).erase x := by
    ext z
    change z ∈ insert y (A.val.erase x) \ B.val ↔ _
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  have hh : (C.val \ B.val).card + 1 = (A.val \ B.val).card := by
    rw [hs,card_erase_add_one hx]
  obtain ⟨p,hp⟩ := swap_walk C B
  exact ⟨.cons adj p,by simpa [hp] using hh⟩
termination_by (A.val \ B.val).card
decreasing_by change (C.val \ B.val).card < (A.val \ B.val).card; omega

private theorem walk_bound {A B : Triple α} (p : (johnsonTriples α).Walk A B) :
    (A.val \ B.val).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons A C B edge _ ih =>
    have sub : A.val \ B.val ⊆ (A.val \ C.val) ∪ (C.val \ B.val) := by
      intro z hz
      simp only [mem_sdiff,mem_union] at *
      tauto
    have hc : (A.val \ C.val).card = 1 := by
      rw [card_sdiff,inter_comm,A.property,show (A.val ∩ C.val).card = 2 from edge]
    have h := (card_le_card sub).trans (card_union_le _ _)
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem johnson_triples_dist (A B : Triple α) :
    (johnsonTriples α).dist A B = 3 - (A.val ∩ B.val).card := by
  obtain ⟨p,hp⟩ := swap_walk A B
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have e := Nat.le_antisymm (hp ▸ SimpleGraph.dist_le p) (hq ▸ walk_bound q)
  simpa only [card_sdiff,inter_comm B.val A.val,A.property] using e

#print axioms johnson_triples_dist

/-- The landmarks are vertices of the Johnson graph, and their graph distances
distinguish every pair of vertices. The family is stored as ground-set triples. -/
@[expose] def DistanceFamily (L : Finset (Finset α)) : Prop :=
  ∃ ht : TripleFamily L, ∀ A B : Triple α,
    (∀ l (hl : l ∈ L), (johnsonTriples α).dist A ⟨l,ht l hl⟩ =
      (johnsonTriples α).dist B ⟨l,ht l hl⟩) → A = B

theorem distanceFamily_iff {L : Finset (Finset α)} :
    DistanceFamily L ↔ TripleFamily L ∧ Resolves L := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨ht,fun A B hA hB he => ?_⟩
    have e := hd ⟨A,hA⟩ ⟨B,hB⟩ (fun l hl => by simp only [johnson_triples_dist,he l hl])
    exact congrArg Subtype.val e
  · rintro ⟨ht,hr⟩
    refine ⟨ht,fun A B he => Subtype.ext (hr _ _ A.property B.property (fun l hl => ?_))⟩
    have h := he l hl
    simp only [johnson_triples_dist] at h
    have h₁ := card_le_card (inter_subset_left : A.val ∩ l ⊆ A.val)
    have h₂ := card_le_card (inter_subset_left : B.val ∩ l ⊆ B.val)
    rw [A.property] at h₁
    rw [B.property] at h₂
    omega

/-- The metric dimension of J(n,3) is the minimum cardinality of a resolving
family in its graph distance. -/
noncomputable def metricDimension (n : ℕ) : ℕ :=
  sInf {k | ∃ L : Finset (Finset (Fin n)), DistanceFamily L ∧ L.card = k}

private theorem exists_distanceFamily (n : ℕ) :
    ∃ k, ∃ L : Finset (Finset (Fin n)), DistanceFamily L ∧ L.card = k := by
  classical
  let M := (univ : Finset (Fin n)).powersetCard 3
  refine ⟨M.card,M,distanceFamily_iff.mpr ⟨fun l hl => (mem_powersetCard.mp hl).2,?_⟩,rfl⟩
  intro A B hA hB he
  have hi := he A (mem_powersetCard.mpr ⟨subset_univ _,hA⟩)
  rw [inter_self] at hi
  have sub := eq_of_subset_of_card_le (inter_subset_right : B ∩ A ⊆ A) hi.le
  have hb := eq_of_subset_of_card_le (inter_subset_left : B ∩ A ⊆ B) (by omega)
  exact sub.symm.trans hb

theorem metricDimension_attained (n : ℕ) :
    ∃ L : Finset (Finset (Fin n)), DistanceFamily L ∧ L.card = metricDimension n :=
  Nat.sInf_mem (exists_distanceFamily n)

theorem metricDimension_le {n : ℕ} {L : Finset (Finset (Fin n))} (h : DistanceFamily L) :
    metricDimension n ≤ L.card := Nat.sInf_le ⟨L,h,rfl⟩

end KiwiLean.Wave32_3
