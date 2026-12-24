import KiwiLean.R418.RobustCut

/-! Read types of *individual* markers over fixed pads and a chosen point
from the cut counts of increasing lists, including when a cut is not visible
at binary arity. -/
namespace KiwiLean.R418

open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- The order on the pads has the same gap at `x` and `z`, including
strict disjointness. No separate witness for each gap/data pair is used. -/
def CommonGap (P : Finset ι) (x z : ι) :=
  ∀ a ∈ P, (a < x ∧ a < z) ∨ (x < a ∧ z < a)

noncomputable def inLeft (P : Finset ι) (L : Set ι) : ℕ := by
  classical exact (P.filter (· ∈ L)).card

def MarkerMatch (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α)
    (P : Finset ι) (x z : ι) : Prop :=
  ∃ g ∈ G, g y = y ∧ (∀ a ∈ P, g (I a) = I a) ∧ g (I x) = I z

/-- Replacing the sole moving point within a common pad gap preserves
all ranks of the pads. Both lists are sorted lists in the *original*
index order; an ambient automorphism of that order is not assumed. -/
theorem paired_marker_lists (P : Finset ι) (x z : ι) (gap : CommonGap P x z) :
    ∃ p q : Fin (P.card+1) ↪o ι, indexBlock p = insert x P ∧ indexBlock q = insert z P ∧
      ∀ j, q j = if p j = x then z else p j := by
  classical
  have hx : x ∉ P := fun H => (gap x H).elim (fun h => h.1.false) (fun h => h.1.false)
  have hz : z ∉ P := fun H => (gap z H).elim (fun h => h.2.false) (fun h => h.2.false)
  let p := (insert x P).orderEmbOfFin (card_insert_of_notMem hx)
  let q := (insert z P).orderEmbOfFin (card_insert_of_notMem hz)
  let f (j : Fin (P.card+1)) := if p j = x then z else p j
  have pin (j) : p j ∈ insert x P := (insert x P).orderEmbOfFin_mem _ j
  have inP (j) (h : p j ≠ x) : p j ∈ P := (mem_insert.mp (pin j)).resolve_left h
  have fin (j) : f j ∈ insert z P := by
    dsimp [f]; split_ifs with h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (inP j h)
  have inc : StrictMono f := by
    intro i j hij
    have H := p.strictMono hij
    by_cases hi : p i = x
    · have hj : p j ≠ x := fun HH => (H.ne (hi.trans HH.symm))
      simp only [f,hi,ite_true,hj,ite_false]
      rcases gap _ (inP j hj) with h | h
      · exact False.elim ((hi ▸ H).not_gt h.1)
      · exact h.2
    · by_cases hj : p j = x
      · simp only [f,hi,ite_false,hj,ite_true]
        rcases gap _ (inP i hi) with h | h
        · exact h.2
        · exact False.elim ((hj ▸ H).not_gt h.1)
      · simpa only [f,hi,hj,ite_false] using H
  have hf : f = (q : Fin (P.card+1) → ι) := orderEmbOfFin_unique _ fin inc
  exact ⟨p,q,by simp [indexBlock,p],by simp [indexBlock,q],fun j => (congrFun hf j).symm⟩

/-- A one-marker comparison is exactly comparison of the two sorted lists
with all the shared pads, in the stabilizer of the chosen data point. -/
theorem marker_match_iff_lists (I : ι → α) (y : α) (P : Finset ι) (x z : ι) (hx : x ∉ P)
    {n : ℕ} (p q : Fin n ↪o ι) (hs : indexBlock p = insert x P)
    (hm : ∀ j, q j = if p j = x then z else p j) :
    MarkerMatch G I y P x z ↔ MatchOrbit G {y} (I ∘ p) (I ∘ q) := by
  classical
  constructor
  · rintro ⟨g,hg,hy,hpad,hxz⟩
    refine ⟨g,hg,fun a ha => (mem_singleton.mp ha) ▸ hy,?_⟩
    intro j; change g (I (p j)) = I (q j)
    rw [hm]; by_cases H : p j = x
    · simpa only [H,ite_true] using hxz
    · rw [ite_eq_right H]; exact hpad _ ((mem_insert.mp (hs ▸ indexBlock_mem p j)).resolve_left H)
  · rintro ⟨g,hg,hy,hpq⟩
    have find (a : ι) (ha : a ∈ insert x P) : ∃ j, p j = a := by
      rw [← hs] at ha
      obtain ⟨j,_,hj⟩ := mem_map.mp ha; exact ⟨j,hj⟩
    refine ⟨g,hg,hy y (mem_singleton_self _),?_,?_⟩
    · intro a ha
      obtain ⟨j,hj⟩ := find a (mem_insert_of_mem ha)
      have hn : a ≠ x := fun h => hx (h ▸ ha)
      have H := hpq j; change g (I (p j)) = I (q j) at H
      simpa only [hm j,hj,ite_eq_right hn] using H
    · obtain ⟨j,hj⟩ := find x (mem_insert_self _ _)
      have H := hpq j; change g (I (p j)) = I (q j) at H
      simpa only [hm j,hj,ite_true] using H

/-- Arbitrarily many additional pads may be present: two markers on the
same side of the cut have identical types over *all* these pads and y. -/
theorem markers_match_same_side (I : ι → α) (y : α) (J L : Set ι)
    (profile : CutProfileInvariant G I y J L) (P : Finset ι) (x z : ι)
    (gap : CommonGap P x z) (hp : (P : Set ι) ⊆ J) (hx : x ∈ J) (hz : z ∈ J)
    (side : x ∈ L ↔ z ∈ L) : MarkerMatch G I y P x z := by
  classical
  obtain ⟨p,q,hs,ht,hmove⟩ := paired_marker_lists P x z gap
  have xnot : x ∉ P := fun H => (gap x H).elim (fun h => h.1.false) (fun h => h.1.false)
  have znot : z ∉ P := fun H => (gap z H).elim (fun h => h.2.false) (fun h => h.2.false)
  apply (marker_match_iff_lists I y P x z xnot p q hs hmove).mpr
  apply profile _ _ _
  · intro j
    have here : p j ∈ insert x P := hs ▸ indexBlock_mem p j
    rcases mem_insert.mp here with eq|hit
    · rw [eq]; exact hx
    · exact hp hit
  · intro j
    have here : q j ∈ insert z P := ht ▸ indexBlock_mem q j
    rcases mem_insert.mp here with eq|hit
    · rw [eq]; exact hz
    · exact hp hit
  · dsimp [leftCount]; rw [hs,ht]
    by_cases h : x ∈ L
    · simp [Finset.filter_insert,h,side.mp h,xnot,znot]
    · simp [Finset.filter_insert,h,mt side.mpr h]

/-- If the short pad sublist has exactly `r` entries on the left of the
cut and the cut test separates `r` from `r+1`, the cross-cut markers
cannot match. Naming further pads can only preserve this distinction. -/
theorem markers_differ_across (I : ι → α) (y : α) (J L : Set ι) (A P : Finset ι)
    {r : ℕ} (short : A ⊆ P) (hA : (A : Set ι) ⊆ J) (x z : ι) (gap : CommonGap P x z)
    (hx : x ∈ J) (hz : z ∈ J) (left : x ∈ L) (right : z ∉ L)
    (count : inLeft A L = r)
    (test : ∀ p q : Fin (A.card+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      leftCount L p = r → leftCount L q = r+1 → ¬MatchOrbit G {y} (I ∘ p) (I ∘ q)) :
    ¬ MarkerMatch G I y P x z := by
  classical
  unfold inLeft at count
  rintro ⟨g,hg,hy,hpads,hxz⟩
  have sg : CommonGap A x z := fun a ha => gap a (short ha)
  obtain ⟨p,q,hs,ht,hm⟩ := paired_marker_lists A x z sg
  have xnot : x ∉ A := fun H => (sg x H).elim (fun h => h.1.false) (fun h => h.1.false)
  have eq := (marker_match_iff_lists I y A x z xnot p q hs hm).mp
    ⟨g,hg,hy,fun a ha => hpads a (short ha),hxz⟩
  apply test q p _ _ _ _ eq.symm
  · intro j
    have here : q j ∈ insert z A := ht ▸ indexBlock_mem q j
    rcases mem_insert.mp here with eq|hit
    · rw [eq]; exact hz
    · exact hA hit
  · intro j
    have here : p j ∈ insert x A := hs ▸ indexBlock_mem p j
    rcases mem_insert.mp here with eq|hit
    · rw [eq]; exact hx
    · exact hA hit
  · simpa [leftCount,ht,filter_insert,right] using count
  · simp [leftCount,hs,filter_insert,left,xnot,count]

end KiwiLean.R418
