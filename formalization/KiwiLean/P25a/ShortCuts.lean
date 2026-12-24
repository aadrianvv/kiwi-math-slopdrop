import KiwiLean.P25a.BandTests

/-! A short witness on the two open sides is read on any sufficiently
large pair of finite lists, even after arbitrary thinning. The point
paired with the data may itself be omitted from both lists. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι : Type*} [LinearOrder ι] {G : GroupOn α} {I : ℚ → α} {J : ι → α}
    {y z : α} {k : ℕ}

def ShortCuts (G : GroupOn α) (k : ℕ) :=
  ∀ (I : ℚ ↪ α), Carrier G I → ∀ y ∈ PersistentPatch G I, ∀ C : SplitProfile G I y,
    ¬Quiet G I y (C.L ∪ C.R) k

private theorem realize (C : SplitProfile G I y) (p q : Fin k ↪o ℚ)
    (l : ∀ i, p i ∈ C.L) (r : ∀ i, q i ∈ C.R)
    {n a : ℕ} (le : n ≤ k) (ha : a ≤ n) :
    ∃ t : Fin n ↪o ℚ, (∀ i, t i ∈ Set.range p ∪ Set.range q) ∧ leftCount C.L t = a := by
  classical
  have large (u : Fin k ↪o ℚ) : (univ.map u.toEmbedding).card = k := by simp
  obtain ⟨A,hA,cA⟩ := exists_subset_card_eq ((ha.trans le).trans (large p).ge)
  obtain ⟨B,hB,cB⟩ := exists_subset_card_eq
    (((Nat.sub_le n a).trans le).trans (large q).ge)
  have la {t : ℚ} (ht : t ∈ A) : t ∈ C.L ∧ t ∈ Set.range p := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hA ht)
    exact ⟨l i,i,rfl⟩
  have rb {t : ℚ} (ht : t ∈ B) : t ∉ C.L ∧ t ∈ Set.range q := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hB ht)
    exact ⟨fun h => Set.disjoint_left.mp C.separated h (r i),i,rfl⟩
  have dis : Disjoint A B := disjoint_left.mpr (fun _ x z => (rb z).1 (la x).1)
  have card : (A ∪ B).card = n := by rw [card_union_of_disjoint dis,cA,cB]; omega
  have count : (A ∪ B).filter (· ∈ C.L) = A := by
    ext x
    exact ⟨fun h => (mem_union.mp (mem_filter.mp h).1).resolve_right
      (fun z => (rb z).1 (mem_filter.mp h).2),fun h => mem_filter.mpr
      ⟨mem_union_left _ h,(la h).1⟩⟩
  refine ⟨(A ∪ B).orderEmbOfFin card,?_,?_⟩
  · intro j
    exact (mem_union.mp ((A ∪ B).orderEmbOfFin_mem card j)).elim
      (fun h => Or.inl (la h).2) (fun h => Or.inr (rb h).2)
  · simpa only [leftCount,indexBlock,map_orderEmbOfFin_univ,count] using cA

theorem loud (C : SplitProfile G I y) (bad : ¬Quiet G I y (C.L ∪ C.R) k)
    (p q : Fin k ↪o ℚ) (l : ∀ i, p i ∈ C.L) (r : ∀ i, q i ∈ C.R) :
    ¬OrbitIndiscernibleOn G I (Set.range p ∪ Set.range q) {y} := by
  intro good
  apply bad
  intro n le a b ha hb
  obtain ⟨u,hu,cu⟩ := realize C p q l r le (leftCount_le C.L a)
  obtain ⟨v,hv,cv⟩ := realize C p q l r le (leftCount_le C.L b)
  have sub : Set.range p ∪ Set.range q ⊆ C.L ∪ C.R := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact Or.inl (l i)
    · exact Or.inr (r i)
  exact (C.same n a u ha (fun i => sub (hu i)) cu.symm).trans
    ((good n u v hu hv).trans (C.same n v b (fun i => sub (hv i)) hb cv))

theorem track_shift (C : SplitProfile G I y) (bad : ¬Quiet G I y (C.L ∪ C.R) k)
    (g : G) (gy : g.val y = z) (e : ι ↪o ℚ) (ge : ∀ i, g.val (I (e i)) = J i)
    {a : ι} (left : ∀ i, i < a → e i ∈ C.L) (right : ∀ i, a < i → e i ∈ C.R) :
    Tracks G J z a k := by
  intro p q hp hq good
  apply loud C bad (p.trans e) (q.trans e) (fun i => left _ (hp i)) (fun i => right _ (hq i))
  have lift := image_ind (I := I) g⁻¹ (g.val.symm_apply_eq.mpr gy.symm) e
    (fun i => g.val.symm_apply_eq.mpr (ge i).symm) good
  rw [Set.image_union,← Set.range_comp,← Set.range_comp] at lift
  exact lift

theorem finite_witness (C : SplitProfile G I y) (hy : y ∈ PersistentPatch G I) :
    ∃ k, ¬Quiet G I y (C.L ∪ C.R) k := by
  by_contra! h
  exact (C.sides hy).2.2 (fun n => h n n le_rfl)

#print axioms track_shift
end KiwiLean.P25a
