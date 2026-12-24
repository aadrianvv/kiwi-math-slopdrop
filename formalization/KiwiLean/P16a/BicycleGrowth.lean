module

public import KiwiLean.P16a.BicycleTree

/-! Growth of balls in a minimal dense subfamily of labels. -/

@[expose] public section
namespace KiwiLean.P16a.Bicycle
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V] (a b : E → V)
    {A H P : Finset E} {S : Finset V} {k : ℕ} {ρ : ℝ}

/-- Select an inclusion-minimal nonempty family of density at least `ρ`.
Removing all edges incident to a set `S` must remove at least `ρ * |S|` edges. -/
theorem dense_subfamily (hA : A.Nonempty) (hρ : 0 ≤ ρ)
    (hd : ρ * (vertices a b A).card ≤ A.card) :
    ∃ H ⊆ A, H.Nonempty ∧ ∀ S ⊆ vertices a b H,
      ρ * S.card ≤ (incident a b H S).card := by
  classical
  let good (B : Finset E) := B.Nonempty ∧ ρ * (vertices a b B).card ≤ B.card
  obtain ⟨H,hH,hmin⟩ := exists_min_image (A.powerset.filter good) card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hA,hd⟩⟩
  obtain ⟨hsub,hne,hden⟩ := mem_filter.mp hH
  have ha := mem_powerset.mp hsub
  refine ⟨H,ha,hne,?_⟩
  intro S hs
  by_cases hn : S.Nonempty
  · let B := H \ incident a b H S
    have hb : B ⊆ H := sdiff_subset
    have hlt : B ⊂ H := by
      obtain ⟨x,hx⟩ := hn
      obtain ⟨e,he,h⟩ := (mem_vertices a b).mp (hs hx)
      refine (ssubset_iff_of_subset hb).mpr ⟨e, he, fun h' => (mem_sdiff.mp h').2 ?_⟩
      exact mem_filter.mpr ⟨he,by rcases h with rfl|rfl; exact Or.inl hx; exact Or.inr hx⟩
    have hlu : (B.card : ℝ) ≤ ρ * (vertices a b B).card := by
      by_cases h : B.Nonempty
      · by_contra! h'
        exact (card_lt_card hlt).not_ge (hmin B
          (mem_filter.mpr ⟨mem_powerset.mpr (hb.trans ha),h,h'.le⟩))
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp [vertices]
    have hv : vertices a b B ⊆ vertices a b H \ S := by
      intro x hx
      refine mem_sdiff.mpr ⟨vertices_mono a b hb hx, ?_⟩
      obtain ⟨e,he,h⟩ := (mem_vertices a b).mp hx
      intro h'
      exact (mem_sdiff.mp he).2 (mem_filter.mpr
        ⟨hb he,by rcases h with rfl|rfl; exact Or.inl h'; exact Or.inr h'⟩)
    have hc : ((vertices a b B).card : ℝ) + S.card ≤ (vertices a b H).card := by
      exact_mod_cast (Nat.add_le_add_right (card_le_card hv) S.card).trans_eq
        (card_sdiff_add_card_eq_card hs)
    have hb' : (B.card : ℝ) + (incident a b H S).card = H.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show incident a b H S ⊆ H from filter_subset _ _)
    linarith only [hlu,hb',hden,mul_le_mul_of_nonneg_left hc hρ]
  · simp [not_nonempty_iff_eq_empty.mp hn]

variable {a b}

/-- If two additional edges have both endpoints in the explored set, the
paths to their at most four endpoints witness positive excess. -/
theorem Tree.extra (tr : Tree a b H k S P) {B : Finset E}
    (hb : B ⊆ H) (hv : vertices a b B ⊆ S) (hc : S.card < B.card) :
    ∃ U ⊆ H, (vertices a b U).card < U.card ∧ U.card ≤ 4*k+2 := by
  have hmore : 2 ≤ (B \ P).card := by
    have h1 := card_sdiff_add_card_inter B P
    have h2 : (B ∩ P).card ≤ P.card := card_le_card inter_subset_right
    have h3 := tr.count
    omega
  obtain ⟨R,hr,hrc⟩ := exists_subset_card_eq hmore
  have hbr : R ⊆ B := hr.trans sdiff_subset
  have hc' : (vertices a b R).card ≤ 4 := by
    have ha : (R.image a).card ≤ R.card := card_image_le
    have hb : (R.image b).card ≤ R.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨Q,hq,hqc,hqv⟩ := tr.paths _ ((vertices_mono a b hbr).trans hv)
  have hd : Disjoint Q R :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hr he')).2 (hq he)
  refine ⟨Q ∪ R, union_subset (hq.trans tr.edges) (hbr.trans hb), ?_⟩
  rw [vertices_union, card_union_of_disjoint hd, hrc]
  have hk := Nat.mul_le_mul_left k hc'
  omega

/-- After `n` layers, either there is a small positive-excess family or
the ball contains at least `ρ^n` vertices. -/
theorem growth (hH : H.Nonempty) (hρ : 0 ≤ ρ)
    (hd : ∀ S ⊆ vertices a b H, ρ * S.card ≤ (incident a b H S).card)
    (n : ℕ) :
    (∃ U ⊆ H, (vertices a b U).card < U.card ∧ U.card ≤ 4*n+2) ∨
    ∃ S ⊆ vertices a b H, ∃ P, Tree a b H n S P ∧ ρ^n ≤ S.card := by
  induction n with
  | zero =>
    obtain ⟨e,he⟩ := hH
    exact Or.inr ⟨{a e},singleton_subset_iff.mpr ((mem_vertices a b).mpr ⟨e,he,Or.inl rfl⟩),
      ∅,Tree.root _ _,by simp⟩
  | succ n ih =>
    rcases ih with ⟨U,hu,hv,hc⟩ | ⟨S,hs,P,tr,hsize⟩
    · exact Or.inl ⟨U,hu,hv,by omega⟩
    obtain ⟨P',tr'⟩ := tr.step hH
    let B := incident a b H S
    let S' := S ∪ vertices a b B
    have hb : B ⊆ H := filter_subset _ _
    rcases le_or_gt B.card S'.card with hc | hc
    · refine Or.inr ⟨S',union_subset hs (vertices_mono a b hb),P',tr',?_⟩
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hsize hρ).trans
        ((hd S hs).trans (Nat.cast_le.mpr hc))
    · exact Or.inl (tr'.extra hb subset_union_right hc)

end KiwiLean.P16a.Bicycle
