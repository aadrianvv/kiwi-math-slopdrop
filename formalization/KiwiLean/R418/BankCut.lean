import KiwiLean.R418.MovingMarker
import KiwiLean.R418.TwoBank

/-! Read the unique changing adjacent marker in every two-bank source.
The cut test may use its own arity and only a subset of the shared pads.
The comparison over all shared pads is nevertheless *exactly* a single
change, not just a witness that at least one pair differs. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

def leftPadEmb (h k : ℕ) : Fin h ↪o Fin (bankSize h k) :=
  OrderEmbedding.ofStrictMono (bankLeft h k) (fun _ _ H => H)
def rightPadEmb (h k : ℕ) : Fin h ↪o Fin (bankSize h k) :=
  OrderEmbedding.ofStrictMono (bankRight h k) (fun x y H => by change h+(k+1)+x.val < h+(k+1)+y.val; exact Nat.add_lt_add_left H _)

def bankPadSet {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) : Finset ι :=
  univ.map ((leftPadEmb h k).trans a).toEmbedding ∪ univ.map ((rightPadEmb h k).trans b).toEmbedding

def bankMarker {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) (i : Fin k) (j : Fin (k+1)) : ι :=
  if j.val ≤ i.val then a (bankMark h k j) else b (bankMark h k j)

/-- The actual adjacent marker type over the common pads changes in
exactly gap `i`. The number of pads `h` need depend only on the witness
arity. No test involving all the data, or involving D, is postulated. -/
theorem bank_unique_cut (I : ι → α) (y : α) (J L : Set ι)
    (profile : CutProfileInvariant G I y J L) {h k n : ℕ} (r : Fin n)
    (test : ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      leftCount L p = r.val → leftCount L q = r.val+1 → ¬MatchOrbit G {y} (I ∘ p) (I ∘ q))
    (padL : r.val ≤ h) (padR : n-(r.val+1) ≤ h)
    (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (ha : ∀ j, a j ∈ J ∩ L) (hb : ∀ j, b j ∈ J \ L) (i j : Fin k) :
    (¬MarkerMatch G I y (bankPadSet a b) (bankMarker a b i j.castSucc) (bankMarker a b i j.succ)) ↔ j = i := by
  classical
  let LP := univ.map ((leftPadEmb h k).trans a).toEmbedding
  let RP := univ.map ((rightPadEmb h k).trans b).toEmbedding
  let P := LP ∪ RP
  have low {x : ι} (hx : x ∈ LP) : ∃ t : Fin h, a (bankLeft h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have high {x : ι} (hx : x ∈ RP) : ∃ t : Fin h, b (bankRight h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have sub : (P : Set ι) ⊆ J := by
    intro x hx; rcases mem_union.mp hx with l | v
    · obtain ⟨t,rfl⟩ := low l; exact (ha _).1
    · obtain ⟨t,rfl⟩ := high v; exact (hb _).1
  have before (z : Fin (k+1)) (t : Fin h) : a (bankLeft h k t) < bankMarker a b i z := by
    unfold bankMarker; split
    · apply a.strictMono; change t.val < h+z.val; omega
    · exact sep _ _
  have after (z : Fin (k+1)) (t : Fin h) : bankMarker a b i z < b (bankRight h k t) := by
    unfold bankMarker; split
    · exact sep _ _
    · apply b.strictMono; change h+z.val < h+(k+1)+t.val; omega
  have gap (z z' : Fin (k+1)) : CommonGap P (bankMarker a b i z) (bankMarker a b i z') := by
    intro x hx; rcases mem_union.mp hx with l | v
    · obtain ⟨t,rfl⟩ := low l; exact Or.inl ⟨before z t,before z' t⟩
    · obtain ⟨t,rfl⟩ := high v; exact Or.inr ⟨after z t,after z' t⟩
  have source (z : Fin (k+1)) : bankMarker a b i z ∈ J := by
    unfold bankMarker; split <;> first | exact (ha _).1 | exact (hb _).1
  have side (z : Fin (k+1)) : bankMarker a b i z ∈ L ↔ z.val ≤ i.val := by
    by_cases hz : z.val ≤ i.val
    · simpa [bankMarker,hz] using (ha (bankMark h k z)).2
    · simpa [bankMarker,hz] using (hb (bankMark h k z)).2
  change (¬MarkerMatch G I y P _ _) ↔ j = i
  constructor
  · intro hm; by_contra hn
    exact hm (markers_match_same_side I y J L profile P _ _ (gap j.castSucc j.succ) sub (source _) (source _)
      ((side _).trans ((show j.castSucc.val ≤ i.val ↔ j.succ.val ≤ i.val by change j.val≤i.val ↔ j.val+1≤i.val; have ne := Fin.val_ne_of_ne hn; omega).trans (side _).symm)))
  · intro hj; subst j
    have hlc : LP.card = h := by simp [LP]
    have hrc : RP.card = h := by simp [RP]
    obtain ⟨A,hA,hca⟩ := Finset.exists_subset_card_eq (padL.trans hlc.ge)
    obtain ⟨B,hB,hcb⟩ := Finset.exists_subset_card_eq (padR.trans hrc.ge)
    have ds : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy; obtain ⟨t,ht⟩ := low (hA hx); obtain ⟨s,hs⟩ := high (hB hy)
      exact (sep (bankLeft h k t) (bankRight h k s)).ne (ht.trans hs.symm)
    have hs : A ∪ B ⊆ P := union_subset_union hA hB
    have hc : (A ∪ B).card+1 = n := by rw [card_union_of_disjoint ds,hca,hcb]; omega
    have filt : (A ∪ B).filter (· ∈ L) = A := by
      ext x; constructor
      · intro xx; obtain ⟨hx,hxl⟩ := mem_filter.mp xx
        rcases mem_union.mp hx with H | H
        · exact H
        · obtain ⟨t,rfl⟩ := high (hB H); exact False.elim ((hb _).2 hxl)
      · intro H; refine mem_filter.mpr ⟨mem_union_left _ H,?_⟩
        obtain ⟨t,rfl⟩ := low (hA H); exact (ha _).2
    apply markers_differ_across I y J L (A ∪ B) P hs (fun _ H => sub (hs H)) _ _ (gap i.castSucc i.succ)
      (source _) (source _) ((side i.castSucc).mpr (by rfl)) (fun H => by have v := (side i.succ).mp H; change i.val+1≤i.val at v; omega)
    · simpa only [inLeft,filt] using hca
    · rw [hc]; exact test

end KiwiLean.R418
