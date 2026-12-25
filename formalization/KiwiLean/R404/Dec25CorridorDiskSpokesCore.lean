import KiwiLean.R404.Dec25CorridorDiskOrderCore
import KiwiLean.R404.GateAlternation
import KiwiLean.R404.PivotalRimWalk

/-! # The missing boundary pairing follows cyclic order at the central star

For either noninterlacing pairing of four start directions, one pair
can be joined without the center. The other pair uses the center. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock GPSLocal Bridge
open Nolin.Gates
open scoped Classical
open PivotalAngle

def opposite (i j : Fin 6) := i.val + 3 = j.val ∨ j.val + 3 = i.val

abbrev rank (i : Fin 4) : ℤ := i.val

theorem ranked : StrictMono rank := by
  intro i j h
  exact_mod_cast (show i.val < j.val from h)

private theorem separable (p : Equiv.Perm (Fin 4))
    (no : ¬ interlace (rank (p 0)) (rank (p 1)) (rank (p 2)) (rank (p 3))) :
    (p 0).val % 2 ≠ (p 2).val % 2 ∧ (p 1).val % 2 ≠ (p 3).val % 2 := by
  have uniq (i j : Fin 4) (ne : i ≠ j) : (p i).val ≠ (p j).val :=
    fun e => ne (p.injective (Fin.ext e))
  have a := uniq 0 1 (by decide)
  have b := uniq 0 2 (by decide)
  have c := uniq 0 3 (by decide)
  have d := uniq 1 2 (by decide)
  have e := uniq 1 3 (by decide)
  have g := uniq 2 3 (by decide)
  unfold interlace rank at no
  omega

private theorem close_pair {a b c d : Fin 6} (ab : a ≠ b) (ad : a ≠ d)
    (miss : ¬ interlace a.val b.val c.val d.val) :
    ¬opposite a c ∨ ¬opposite b d := by
  have p : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have q : a.val ≠ d.val := fun h => ad (Fin.ext h)
  unfold opposite
  unfold interlace at miss
  omega

variable {V : Set Site} {W : Fin 4 → Set Site} {y : Fin 4 → Site} {dir : Fin 4 → Fin 6}

private theorem pair (zero : (0 : Site) ∈ V) (sub : ∀ i, W i ⊆ V \ {0})
    (off : Pairwise fun i j => Disjoint (W i) (W j))
    (road : ∀ i, Walk (W i) (neighbor (dir i)) (y i)) {a b c d : Fin 4}
    (ab : a ≠ b) (ad : a ≠ d) (cb : c ≠ b) (cd : c ≠ d)
    (short : Walk (W a ∪ W c) (neighbor (dir a)) (neighbor (dir c))) :
    joined V (y a) (y c) (y b) (y d) := by
  have cover (i j : Fin 4) : W i ∪ W j ⊆ V \ {0} := union_subset (sub _) (sub _)
  let A := W a ∪ W c
  let B := insert (0:Site) (W b ∪ W d)
  have path (i : Fin 4) (h : W i ⊆ B) : Walk B 0 (y i) :=
    ((Walk.refl (mem_insert _ _)).tail (neighbor_adjacent _) (h (road i).1)).trans ((road i).mono h)
  refine ⟨A,B,(cover a c).trans sdiff_subset,
    insert_subset zero ((cover b d).trans sdiff_subset),?_,
    ((road a).symm.mono subset_union_left).trans (short.trans ((road c).mono subset_union_right)),
    (path b (subset_union_left.trans (subset_insert _ _))).symm.trans
      (path d (subset_union_right.trans (subset_insert _ _)))⟩
  have clear : Disjoint A (W b ∪ W d) := by
    simp only [A,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨off ab,off cb⟩,off ad,off cd⟩
  apply Set.disjoint_left.mpr
  rintro z h (e|k)
  · exact (cover a c h).2 e
  exact Set.disjoint_left.mp clear h k

theorem order (zero : (0 : Site) ∈ V) (sub : ∀ i, W i ⊆ V \ {0})
    (off : Pairwise fun i j => Disjoint (W i) (W j))
    (road : ∀ i, Walk (W i) (neighbor (dir i)) (y i)) (sorted : StrictMono dir)
    (short : ∀ i j : Fin 4, i.val % 2 ≠ j.val % 2 → ¬ opposite (dir i) (dir j) →
      Walk (W i ∪ W j) (neighbor (dir i)) (neighbor (dir j)))
    (p : Equiv.Perm (Fin 4)) (miss : ¬ joined V (y (p 0)) (y (p 2)) (y (p 1)) (y (p 3))) :
    interlace (rank (p 0)) (rank (p 1)) (rank (p 2)) (rank (p 3)) := by
  by_contra no
  obtain ⟨ac,bd⟩ := separable p no
  have out : ¬interlace (dir (p 0)).val (dir (p 1)).val (dir (p 2)).val (dir (p 3)).val := by
    simp only [interlace,Nat.cast_lt,← Fin.lt_def,sorted.lt_iff_lt]
    simpa only [interlace,rank,Nat.cast_lt,← Fin.lt_def] using no
  rcases close_pair (sorted.injective.ne (p.injective.ne (by decide)))
    (sorted.injective.ne (p.injective.ne (by decide))) out with h|h
  · exact miss (pair zero sub off road (p.injective.ne (by decide)) (p.injective.ne (by decide))
      (p.injective.ne (by decide)) (p.injective.ne (by decide)) (short _ _ ac h))
  obtain ⟨A,B,sa,sb,dis,wa,wb⟩ := pair (b:=p 0) (d:=p 2) zero sub off road
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (short _ _ bd h)
  exact miss ⟨B,A,sb,sa,dis.symm,wb,wa⟩

#print axioms order
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim

