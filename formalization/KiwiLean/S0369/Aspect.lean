import KiwiLean.S0369.Main

/-!
# S0369: failure at an arbitrarily slowly unbounded aspect ratio

The ranked counterexample of `KiwiLean.S0369.Main` uses a digit box `A₀ = {0,…,q-1}^N`
paired with the standard basis.  This file adds the refining construction of the sidecar
manuscript: the digit example is multiplied by an interval so that the density stays at
least a prescribed `δ` and the total aspect ratio `|A| / |B|` grows arbitrarily slowly,
while every rectangle of relative size `c` still has a full sumset larger than `C |A|`.

Concretely, with `N = m + 1 + 1`, `A = A₀ × {0,…,HL-1}`, `B = B₀ × {0,…,L-1}` and the
graph keeping the pairs whose digit is at most `q - 2` whose last coordinates sum to at
most `HL - 1`:

* the edge density is `(1 - 1/q) (1 - (L-1)/(2HL))`, in particular at least
  `(1 - 1/q) (1 - 1/H)`;
* the restricted sumset is `(A₀ \ {0}) × {0,…,HL-1}`, strictly smaller than `A`;
* every rectangle with `|A'| ≥ c|A|`, `|B'| ≥ c|B|` has `|A' + B'| ≥ (c^4/512)(1 + N/q)|A|`,
  uniformly in `L`, by a fibre count on the first coordinate and the base minimax bound.
-/

namespace KiwiLean.S0369
open Finset

/-- Rows of the first set: digit vectors times an interval of length `HL`. -/
abbrev RowA (N q HL : ℕ) : Type := (Fin N → Fin q) × Fin HL

/-- Rows of the second set: basis indices times an interval of length `L`. -/
abbrev RowB (N L : ℕ) : Type := Fin N × Fin L

/-- A potential edge, split so that the digit and last-coordinate conditions factor. -/
abbrev Cell (N q HL L : ℕ) : Type := ((Fin N → Fin q) × Fin N) × (Fin HL × Fin L)

/-- The ambient group of sums: digit sums together with the last coordinate. -/
abbrev SumSp (N : ℕ) : Type := (Fin N → ℕ) × ℕ

/-- The digit condition of an edge. -/
abbrev cellDigit {N q HL L : ℕ} (z : Cell N q HL L) : Prop := (z.1.1 z.1.2).val ≤ q - 2

/-- The last-coordinate condition of an edge. -/
abbrev cellLast {N q HL L : ℕ} (z : Cell N q HL L) : Prop := z.2.1.val + z.2.2.val ≤ HL - 1

/-- The sum of an edge. -/
def cellSum {N q HL L : ℕ} (z : Cell N q HL L) : SumSp N :=
  (addE z.1.1 z.1.2, z.2.1.val + z.2.2.val)

/-- The first row of a potential edge. -/
def rowOf {N q HL L : ℕ} (z : Cell N q HL L) : RowA N q HL := (z.1.1, z.2.1)

/-- The second row of a potential edge. -/
def colOf {N q HL L : ℕ} (z : Cell N q HL L) : RowB N L := (z.1.2, z.2.2)

/-- The first set. -/
def allA (N q HL : ℕ) : Finset (RowA N q HL) := Finset.univ

/-- The second set. -/
def allB (N L : ℕ) : Finset (RowB N L) := Finset.univ

/-- The graph: digit at most `q - 2` and last-coordinate sum at most `HL - 1`. -/
def edges (N q HL L : ℕ) : Finset (Cell N q HL L) :=
  (Finset.univ : Finset (Cell N q HL L)).filter (fun z => cellDigit z ∧ cellLast z)

theorem mem_edges {N q HL L : ℕ} {z : Cell N q HL L} :
    z ∈ edges N q HL L ↔ cellDigit z ∧ cellLast z := by
  rw [edges, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The restricted sumset of a rectangle of the two sets. -/
def rectSum {N q HL L : ℕ} (A' : Finset (RowA N q HL)) (B' : Finset (RowB N L)) :
    Finset (SumSp N) :=
  ((Finset.univ : Finset (Cell N q HL L)).filter
      (fun z => rowOf z ∈ A' ∧ colOf z ∈ B' ∧ cellDigit z ∧ cellLast z)).image cellSum

theorem mem_graphPairs {N q : ℕ} {A : Finset (Fin N → Fin q)} {I : Finset (Fin N)}
    {p : (Fin N → Fin q) × Fin N} :
    p ∈ graphPairs A I ↔ p ∈ A.product I ∧ (p.1 p.2).val ≤ q - 2 := Finset.mem_filter

theorem card_allA (N q HL : ℕ) : (allA N q HL).card = q ^ N * HL := by
  rw [allA, Finset.card_univ, Fintype.card_prod, Fintype.card_fun]
  simp

theorem card_allB (N L : ℕ) : (allB N L).card = N * L := by
  rw [allB, Finset.card_univ, Fintype.card_prod]
  simp

/-- The last-coordinate pairs with a short first component. -/
def lastSmall (HL L : ℕ) : Finset (Fin HL × Fin L) :=
  ((Finset.univ : Finset (Fin HL)).filter (fun u => u.val < HL - L)).product
    (Finset.univ : Finset (Fin L))

theorem card_filter_lt {HL L : ℕ} (_h : L ≤ HL) :
    ((Finset.univ : Finset (Fin HL)).filter (fun u => u.val < HL - L)).card = HL - L := by
  have hset : ((Finset.univ : Finset (Fin HL)).filter (fun u => u.val < HL - L))
      = (Finset.univ : Finset (Fin (HL - L))).image (Fin.castLE (Nat.sub_le HL L)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      exact ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
    · rintro ⟨v, -, rfl⟩
      simp
  rw [hset, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
    Fintype.card_fin]

theorem mem_lastSmall {HL L : ℕ} {p : Fin HL × Fin L} :
    p ∈ lastSmall HL L ↔ p.1.val < HL - L := by
  rw [lastSmall, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter]
  simp

theorem card_lastSmall {HL L : ℕ} (h : L ≤ HL) : (lastSmall HL L).card = (HL - L) * L := by
  rw [lastSmall, Finset.product_eq_sprod, Finset.card_product, card_filter_lt h, Finset.card_univ,
    Fintype.card_fin]

theorem val_lt_add_le {HL L u v : ℕ} (hu : u < HL - L) (hv : v < L) (h : L ≤ HL) :
    u + v ≤ HL - 1 := by omega

theorem lastSmall_subset_edges {N q HL L : ℕ} (h : L ≤ HL) :
    (graphPairs (Finset.univ : Finset (Fin N → Fin q)) (Finset.univ : Finset (Fin N))).product
        (lastSmall HL L) ⊆ edges N q HL L := by
  intro z hz
  rw [Finset.product_eq_sprod, Finset.mem_product] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hdig : (z.1.1 z.1.2).val ≤ q - 2 := (mem_graphPairs.mp hz1).2
  have hlt : z.2.1.val < HL - L := mem_lastSmall.mp hz2
  exact mem_edges.mpr ⟨hdig, val_lt_add_le hlt z.2.2.isLt h⟩

theorem card_edges_ge {N q HL L : ℕ} (h : L ≤ HL) :
    (graphPairs (Finset.univ : Finset (Fin N → Fin q)) (Finset.univ : Finset (Fin N))).card
        * ((HL - L) * L) ≤ (edges N q HL L).card := by
  have hsub := lastSmall_subset_edges (N := N) (q := q) h
  have hcard : ((graphPairs (Finset.univ : Finset (Fin N → Fin q))
        (Finset.univ : Finset (Fin N))).product (lastSmall HL L)).card
      = (graphPairs (Finset.univ : Finset (Fin N → Fin q)) (Finset.univ : Finset (Fin N))).card
        * ((HL - L) * L) := by
    rw [Finset.product_eq_sprod, Finset.card_product, card_lastSmall h]
  rw [← hcard]
  exact Finset.card_le_card hsub


/-! ## The restricted sumset of the whole rectangle -/

/-- The digit vectors of the box except zero. -/
def nonzeroDigits (N q : ℕ) : Finset (Fin N → ℕ) := (digitImage N q).erase 0

/-- The expected restricted sumset: nonzero digit vectors times the whole last interval. -/
def imageSet (N q HL : ℕ) : Finset (SumSp N) :=
  ((nonzeroDigits N q).product (Finset.univ : Finset (Fin HL))).image
    (fun p => (p.1, p.2.val))

/-- The restricted sumset of the whole first set with the whole second set. -/
def prodSum (N q HL L : ℕ) : Finset (SumSp N) := rectSum (allA N q HL) (allB N L)

theorem prodSum_eq_image_edges {N q HL L : ℕ} :
    prodSum N q HL L = (edges N q HL L).image cellSum := by
  ext s
  rw [prodSum, rectSum, edges, allA, allB]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem addE_ne_zero {N q : ℕ} (a : Fin N → Fin q) (i : Fin N) :
    addE a i ≠ 0 := by
  intro h
  have h2 := congrFun h i
  rw [addE_self] at h2
  simp only [Pi.zero_apply] at h2
  omega

theorem prodSum_subset_imageSet {N q HL L : ℕ} (hq : 2 ≤ q) :
    prodSum N q HL L ⊆ imageSet N q HL := by
  intro s hs
  rw [prodSum_eq_image_edges, Finset.mem_image] at hs
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨hdig, hlast⟩ := mem_edges.mp hz
  have hmem : addE z.1.1 z.1.2 ∈ nonzeroDigits N q :=
    Finset.mem_erase.mpr ⟨addE_ne_zero z.1.1 z.1.2, addE_mem_digitImage hq hdig⟩
  have hlt : z.2.1.val + z.2.2.val < HL := by
    have := z.2.2.isLt
    omega
  rw [imageSet, Finset.mem_image]
  refine ⟨(addE z.1.1 z.1.2, ⟨z.2.1.val + z.2.2.val, hlt⟩), ?_, rfl⟩
  rw [Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨hmem, Finset.mem_univ _⟩

theorem exists_update_addE {N q : ℕ} (hq : 2 ≤ q) {y : Fin N → ℕ}
    (hy : y ∈ digitImage N q) (hy0 : y ≠ 0) :
    ∃ (i : Fin N) (a : Fin N → Fin q), (a i).val ≤ q - 2 ∧ addE a i = y := by
  classical
  simp only [digitImage, Finset.mem_image, Finset.mem_univ, true_and] at hy
  obtain ⟨a₀, rfl⟩ := hy
  have hex : ∃ i, (a₀ i).val ≠ 0 := by
    by_contra h
    have hall : ∀ i, (a₀ i).val = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    exact hy0 (funext fun i => by simp [hall i])
  obtain ⟨i, hi⟩ := hex
  have hlt : (a₀ i).val - 1 < q := by have := (a₀ i).isLt; omega
  refine ⟨i, Function.update a₀ i ⟨(a₀ i).val - 1, hlt⟩, ?_, ?_⟩
  · have h1 : ((Function.update a₀ i ⟨(a₀ i).val - 1, hlt⟩) i).val = (a₀ i).val - 1 := by simp
    rw [h1]
    omega
  · funext j
    by_cases hj : j = i
    · rw [hj, addE_self]
      have h1 : ((Function.update a₀ i ⟨(a₀ i).val - 1, hlt⟩) i).val = (a₀ i).val - 1 := by simp
      rw [h1]
      omega
    · rw [addE_of_ne hj]
      have h1 : ((Function.update a₀ i ⟨(a₀ i).val - 1, hlt⟩) j).val = (a₀ j).val := by
        rw [Function.update_of_ne hj]
      rw [h1]

theorem imageSet_subset_prodSum {N q HL L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    imageSet N q HL ⊆ prodSum N q HL L := by
  intro s hs
  rw [imageSet, Finset.mem_image] at hs
  obtain ⟨⟨y, u⟩, hmem, he⟩ := hs
  rw [Finset.product_eq_sprod, Finset.mem_product] at hmem
  obtain ⟨hmem, -⟩ := hmem
  obtain ⟨hyne, hyd⟩ := Finset.mem_erase.mp hmem
  obtain ⟨i, a, hdig, hadd⟩ := exists_update_addE hq hyd hyne
  rw [← he, prodSum_eq_image_edges, Finset.mem_image]
  refine ⟨((a, i), (u, ⟨0, hL⟩)), ?_, ?_⟩
  · rw [mem_edges]
    refine ⟨hdig, ?_⟩
    show u.val + 0 ≤ HL - 1
    have := u.isLt
    omega
  · rw [cellSum]
    simp [hadd]

theorem prodSum_eq_imageSet {N q HL L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    prodSum N q HL L = imageSet N q HL :=
  Finset.Subset.antisymm (prodSum_subset_imageSet hq) (imageSet_subset_prodSum hq hL)

theorem card_imageSet {N q HL : ℕ} (hq : 1 ≤ q) :
    (imageSet N q HL).card = (q ^ N - 1) * HL := by
  have hinj : Function.Injective
      (fun p : (Fin N → ℕ) × Fin HL => ((p.1 : Fin N → ℕ), p.2.val)) := by
    rintro ⟨y, u⟩ ⟨y', u'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hv⟩ := h
    exact Prod.ext rfl (Fin.ext hv)
  rw [imageSet, Finset.card_image_of_injective _ hinj, Finset.product_eq_sprod,
    Finset.card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [nonzeroDigits, Finset.card_erase_of_mem (zero_mem_digitImage N q (by omega)),
    card_digitImage]

theorem card_prodSum {N q HL L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    (prodSum N q HL L).card = (q ^ N - 1) * HL := by
  have hq1 : 1 ≤ q := by omega
  rw [prodSum_eq_imageSet hq hL, card_imageSet (N := N) (q := q) (HL := HL) hq1]

theorem prodSum_card_lt {N q HL L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hHL : 1 ≤ HL) :
    (prodSum N q HL L).card < (allA N q HL).card := by
  rw [card_prodSum hq hL, card_allA]
  refine Nat.mul_lt_mul_of_pos_right ?_ hHL
  have h1 : 0 < q ^ N := pow_pos (by omega) N
  omega

end KiwiLean.S0369
