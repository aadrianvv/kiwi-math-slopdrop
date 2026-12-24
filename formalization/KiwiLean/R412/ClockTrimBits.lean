import KiwiLean.R412.ClockFixedPoint

/-!
# R412: the deletion computation preserves the input grid

The statements include every partial sum, not just the value after
cancellation. Scales appear only once, multiplying the retained
coordinate. Label masses are added but used only in comparisons.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact.MeshRat
open Threshold

variable {X I : Type*} {d b : ℕ} {a r x : ℚ} {D : Marking I ℚ}

lemma grid (hr : MeshRat d b r)
    (hl : ∀ i ∈ D.labels, MeshRat d b (D.lo i))
    (hu : ∀ i ∈ D.labels, MeshRat d b (D.hi i)) {t : ℚ}
    (ht : t ∈ D.grid a r) : MeshRat d b t := by
  rcases mem_insert.mp ht with h|h
  · rwa [h]
  rcases mem_union.mp (mem_filter.mp h).1 with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hl i hi
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact hu i hi

lemma prior (ha : MeshRat d b a) {S : Finset ℚ} (hs : ∀ t ∈ S, MeshRat d b t) (t : ℚ) :
    MeshRat d b (prev S a t) := by
  have hh : prev S a t ∈ insert a (S.filter (· < t)) := max'_mem _ (insert_nonempty _ _)
  rcases mem_insert.mp hh with he|h
  · rwa [he]
  exact hs _ (mem_filter.mp h).1

lemma cut (ha : MeshRat d b a) {S : Finset ℚ} (hs : ∀ t ∈ S, MeshRat d b t) {t : ℚ}
    (ht : t ∈ S) (hx : MeshRat d b x) (B : ℚ) (load : ℚ → ℚ) :
    MeshRat d (b+1) (cell S a B load t x) := by
  rw [cell]
  split
  · exact (hx.smaller (hs t ht)).sub (hx.smaller (ha.prior hs t))
  exact zero

lemma marks_sum (hm : ∀ i ∈ D.labels, MeshRat d b (D.mass i))
    {S : Finset I} (hs : S ⊆ D.labels) (t : ℚ) :
    MeshRat d (b+D.labels.card)
      (∑ i ∈ S, if D.lo i < t ∧ t ≤ D.hi i then D.mass i else 0) := by
  apply sum (card_le_card hs)
  intro i hi
  split
  · exact hm i (hs hi)
  exact zero

lemma trim_sum (ha : MeshRat d b a) (hr : MeshRat d b r)
    (hl : ∀ i ∈ D.labels, MeshRat d b (D.lo i))
    (hu : ∀ i ∈ D.labels, MeshRat d b (D.hi i))
    (hx : MeshRat d b x) {S : Finset ℚ} (hs : S ⊆ D.grid a r) (B : ℚ) :
    MeshRat d (b+1+(2*D.labels.card+1)) (∑ t ∈ S, cell (D.grid a r) a B D.load t x) :=
  sum ((card_le_card hs).trans (D.grid_size a r))
    (fun _ ht => cut ha (fun _ => grid hr hl hu) (hs ht) hx B D.load)

lemma low {f : X → ℚ} (hf : ∀ i, MeshRat d b (f i)) (z : X) (F : Finset X) :
    MeshRat d b (lowQ z F f) := by
  rw [lowQ]
  split
  · exact inf _ (fun i _ => hf i)
  exact hf z

lemma high {f : X → ℚ} (hf : ∀ i, MeshRat d b (f i)) (z : X) (F : Finset X) :
    MeshRat d b (highQ z F f) := by
  rw [highQ]
  split
  · exact sup _ (fun i _ => hf i)
  exact hf z

lemma wall {f : X → X → ℚ} (hf : ∀ i j, MeshRat d b (f i j))
    (ha : MeshRat d b a) (F : Finset X) (z : X) : MeshRat d b (wallQ f F a z) := by
  rw [wallQ]
  split
  · exact ha.smaller (inf _ (fun j _ => hf z j))
  exact ha

#print axioms marks_sum
#print axioms trim_sum
end KiwiLean.R412.Bump.Exact.MeshRat
