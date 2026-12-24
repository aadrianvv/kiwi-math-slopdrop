module

public import KiwiLean.P16a.ColorsPairs

/-! Deterministic thinning by coloring the later positions of a support,
pairing equal first endpoints and extracting bicycles on second endpoints. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle
noncomputable section

variable {ι V W C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- The guaranteed excess over the first endpoints after selecting two colors. -/
def colorBound (n v k : ℕ) : ℝ := min ((n:ℝ)/(4*k)) ((n:ℝ)^2/(16*v*k^2))

/-- Each pair becomes an edge between its two second endpoints. Lifting a
selected edge gives two labels while introducing at most one first endpoint. -/
theorem thin_endpoints (E : Finset ι) (x : ι → V) (y : ι → W) (c : ι → C)
    {v w k r : ℕ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hw : 4*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 8*(r:ℝ) ≤ colorBound E.card v k) :
    ∃ A ⊆ E, (A.image c).card ≤ 2 ∧
      (A.image x).card + (A.image y).card + r ≤ A.card ∧
      (A.card : ℝ) ≤ 96 * r * Real.log (2*w) := by
  obtain ⟨P,hP,hpair,hcolors,hgain⟩ := paired_colors E x c hv hk hx hc hn
  have hw' : 2*w ≤ P.card := by
    have := hw.trans hgain
    exact_mod_cast (show 2*(w:ℝ) ≤ P.card by linarith)
  have hr' : 4*r ≤ P.card := by
    have := hr.trans hgain
    exact_mod_cast (show 4*(r:ℝ) ≤ P.card by linarith)
  have hy' : (vertices (fun p : ι × ι => y p.1) (fun p => y p.2) P).card ≤ w := by
    rw [← labels_image]
    exact (card_le_card (image_subset_image hP)).trans hy
  obtain ⟨Q,hq,hsize,hcost⟩ := dense_bicycles _ _ P hy' hw' hr'
  have hsub : labels Q ⊆ labels P := vertices_mono _ _ hq
  have hp := hpair.subset hq
  refine ⟨labels Q,hsub.trans hP,(card_le_card (image_subset_image hsub)).trans hcolors,?_,?_⟩
  · rw [labels_image Q y, hp.count]
    have := hp.first_le
    omega
  · rw [hp.count, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hcost]

/-- A common reservoir and a color-dependent set of at most `L` additional
symbols absorb all later positions. Pay once for the reservoir and twice
for this latter bound. -/
theorem thin_supports (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (R : Finset V) (tail : C → Finset V)
    {v w k s L : ℕ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hs : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ R ∪ tail (c i))
    (ht : ∀ j ∈ E.image c, (tail j).card ≤ L)
    (hw : 4*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 8*((s + R.card + 2*L : ℕ):ℝ) ≤ colorBound E.card v k) :
    ∃ A ⊆ E, (A.biUnion P).card + s ≤ A.card ∧
      (A.card : ℝ) ≤ 96 * ((s + R.card + 2*L : ℕ):ℝ) * Real.log (2*w) := by
  obtain ⟨A,ha,hcolors,hgain,hcost⟩ := thin_endpoints E x y c hv hk hx hy hc hn hw hr
  have hsub : A.biUnion P ⊆ (A.image x ∪ A.image y) ∪ R ∪ (A.image c).biUnion tail := by
    refine biUnion_subset.mpr fun i hi => (hs i (ha hi)).trans ?_
    refine union_subset_union (union_subset_union ?_ Subset.rfl) ?_
    · exact insert_subset (mem_union_left _ (mem_image_of_mem x hi))
        (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem y hi)))
    · exact fun _ h => mem_biUnion.mpr ⟨c i,mem_image_of_mem _ hi,h⟩
  have hb : ((A.image c).biUnion tail).card ≤ 2*L :=
    (card_biUnion_le_card_mul _ _ L fun j hj => ht j (image_subset_image ha hj)).trans
      (Nat.mul_le_mul_right L hcolors)
  refine ⟨A,ha,?_,hcost⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le (A.image x ∪ A.image y) R
  have := card_union_le (A.image x) (A.image y)
  omega

end
end KiwiLean.P16a
