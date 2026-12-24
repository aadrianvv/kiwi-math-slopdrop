import KiwiLean.R418.CutProfileBase
import Mathlib.Tactic.Push

/-! R418 §3, robust cut tests. The model-theoretic input is only the
same-cut-profile matching statement supplied by mutual indiscernibility
on the two sides. The distinguishing adjacent pair and removal of finite
exceptions are conclusions in the actual permutation action. -/
namespace KiwiLean.R418

open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

lemma leftCount_le (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : leftCount L p ≤ n := by
  classical
  calc leftCount L p ≤ (indexBlock p).card := card_le_card (filter_subset _ _)
       _ = n := indexBlock_card p

/-- Realize every cut profile on two infinite sides by a genuine increasing
finite list of distinct indices, not just a list of hypothetical types. -/
theorem realize_left_count (J L : Set ι) (hL : (J ∩ L).Infinite) (hR : (J \ L).Infinite)
    {n r : ℕ} (hr : r ≤ n) :
    ∃ p : Fin n ↪o ι, (∀ j, p j ∈ J) ∧ leftCount L p = r := by
  classical
  obtain ⟨A,hA,hca⟩ := hL.exists_subset_card_eq r
  obtain ⟨B,hB,hcb⟩ := hR.exists_subset_card_eq (n-r)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x ha hb => (hB hb).2 (hA ha).2)
  have hcard : (A ∪ B).card = n := by rw [card_union_of_disjoint dis,hca,hcb]; omega
  let p := (A ∪ B).orderEmbOfFin hcard
  have sub : ∀ j, p j ∈ J := fun j =>
    (mem_union.mp ((A ∪ B).orderEmbOfFin_mem hcard j)).elim (fun ha => (hA ha).1) (fun hb => (hB hb).1)
  have hfilter : (A ∪ B).filter (· ∈ L) = A := by
    ext x; constructor
    · intro h
      obtain ⟨hx,hl⟩ := mem_filter.mp h
      exact (mem_union.mp hx).elim id (fun hb => False.elim ((hB hb).2 hl))
    · intro ha; exact mem_filter.mpr ⟨mem_union_left _ ha,(hA ha).2⟩
  refine ⟨p,sub,?_⟩
  simpa only [leftCount,indexBlock,p,Finset.map_orderEmbOfFin_univ,hfilter] using hca

/-- Persistent failure yields two *adjacent* left counts whose whole types
are different, uniformly over all lists realizing the two counts. This is
where a single moving marker, rather than a fresh list per cut, suffices. -/
theorem adjacent_cut_witness (I : ι → α) (y : α) (J L : Set ι)
    (hL : (J ∩ L).Infinite) (hR : (J \ L).Infinite)
    (profile : CutProfileInvariant G I y J L) (fail : ¬ OrbitIndiscernibleOn G I J {y}) :
    ∃ (n : ℕ) (r : Fin n), ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      leftCount L p = r.val → leftCount L q = r.val+1 → ¬MatchOrbit G {y} (I ∘ p) (I ∘ q) := by
  classical
  unfold OrbitIndiscernibleOn at fail
  push Not at fail
  obtain ⟨n,p,q,hp,hq,hbad⟩ := fail
  choose a ha hcount using (fun j : Fin (n+1) => realize_left_count J L hL hR (Nat.le_of_lt_succ j.isLt))
  have breaks : ∃ r : Fin n, ¬MatchOrbit G {y} (I ∘ a r.castSucc) (I ∘ a r.succ) := by
    by_contra! h
    have path (i : Fin (n+1)) : MatchOrbit G {y} (I ∘ a 0) (I ∘ a i) :=
      Fin.induction (MatchOrbit.refl ..) (fun j ih => ih.trans (h j)) i
    let i : Fin (n+1) := ⟨leftCount L p,Nat.lt_succ_of_le (leftCount_le L p)⟩
    let j : Fin (n+1) := ⟨leftCount L q,Nat.lt_succ_of_le (leftCount_le L q)⟩
    exact hbad ((profile n p (a i) hp (ha i) (hcount i).symm).trans
      ((path i).symm.trans ((path j).trans (profile n (a j) q (ha j) hq (hcount j)))))
  obtain ⟨r,hbreak⟩ := breaks
  refine ⟨n,r,?_⟩
  intro p' q' hp' hq' hr hs H
  exact hbreak ((profile n (a r.castSucc) p' (ha _) hp' ((hcount _).trans hr.symm)).trans
    (H.trans (profile n q' (a r.succ) hq' (ha _) (hs.trans (hcount r.succ).symm))))

/-- An exterior point for which some finite deletion works needs no more
exceptions inside the cut-deleted sequence `J`: all left counts from J
can already be realized away from that finite deletion. -/
theorem restore_cut_sequence (I : ι → α) (y : α) (J L : Set ι)
    (hL : (J ∩ L).Infinite) (hR : (J \ L).Infinite)
    (profile : CutProfileInvariant G I y J L) (E : Finset ι)
    (quiet : OrbitIndiscernibleOn G I (J \ (E : Set ι)) {y}) : OrbitIndiscernibleOn G I J {y} := by
  classical
  let T := J \ (E : Set ι)
  have hl' : (T ∩ L).Infinite := (hL.sdiff E.finite_toSet).mono (fun x h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  have hr' : (T \ L).Infinite := (hR.sdiff E.finite_toSet).mono (fun x h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  intro n p q hp hq
  obtain ⟨u,hu,cu⟩ := realize_left_count T L hl' hr' (leftCount_le L p)
  obtain ⟨v,hv,cv⟩ := realize_left_count T L hl' hr' (leftCount_le L q)
  exact (profile n p u hp (fun j => (hu j).1) cu.symm).trans
    ((quiet n u v hu hv).trans (profile n v q (fun j => (hv j).1) hq cv))

end KiwiLean.R418
