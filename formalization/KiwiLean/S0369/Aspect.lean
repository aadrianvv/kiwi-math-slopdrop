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

/-! ## Fibres over the first coordinate and the large-fibre sets -/

theorem card_eq_sum_slice {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (W : Finset (α × β)) :
    W.card = ∑ a : α, (W.filter (fun w => w.1 = a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset α))
    (fun x _ => Finset.mem_univ x.1)]

/-- The fibre of a rectangle over a digit vector. -/
def fibA {N q HL : ℕ} (A' : Finset (RowA N q HL)) (x : Fin N → Fin q) : Finset (Fin HL) :=
  (A'.filter (fun p => p.1 = x)).image Prod.snd

/-- The fibre of a rectangle over a basis index. -/
def fibB {N L : ℕ} (B' : Finset (RowB N L)) (i : Fin N) : Finset (Fin L) :=
  (B'.filter (fun p => p.1 = i)).image Prod.snd

theorem mem_fibA {N q HL : ℕ} {A' : Finset (RowA N q HL)} {x : Fin N → Fin q} {u : Fin HL} :
    u ∈ fibA A' x ↔ (x, u) ∈ A' := by
  constructor
  · intro h
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp h
    obtain ⟨hpA, hp1⟩ := Finset.mem_filter.mp hp
    rw [← hp2, ← hp1]
    exact hpA
  · intro h
    exact Finset.mem_image.mpr ⟨(x, u), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem mem_fibB {N L : ℕ} {B' : Finset (RowB N L)} {i : Fin N} {v : Fin L} :
    v ∈ fibB B' i ↔ (i, v) ∈ B' := by
  constructor
  · intro h
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp h
    obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp
    rw [← hp2, ← hp1]
    exact hpB
  · intro h
    exact Finset.mem_image.mpr ⟨(i, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem card_fibA {N q HL : ℕ} (A' : Finset (RowA N q HL)) (x : Fin N → Fin q) :
    (fibA A' x).card = (A'.filter (fun p => p.1 = x)).card := by
  rw [fibA]
  refine Finset.card_image_of_injOn ?_
  rintro ⟨p1, p2⟩ hp ⟨r1, r2⟩ hr h
  obtain ⟨-, hp1⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hr1⟩ := Finset.mem_filter.mp hr
  exact Prod.ext (hp1.trans hr1.symm) h

theorem card_fibB {N L : ℕ} (B' : Finset (RowB N L)) (i : Fin N) :
    (fibB B' i).card = (B'.filter (fun p => p.1 = i)).card := by
  rw [fibB]
  refine Finset.card_image_of_injOn ?_
  rintro ⟨p1, p2⟩ hp ⟨r1, r2⟩ hr h
  obtain ⟨-, hp1⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hr1⟩ := Finset.mem_filter.mp hr
  exact Prod.ext (hp1.trans hr1.symm) h

theorem card_eq_sum_fibA {N q HL : ℕ} (A' : Finset (RowA N q HL)) :
    A'.card = ∑ x : Fin N → Fin q, (fibA A' x).card := by
  rw [card_eq_sum_slice A']
  exact Finset.sum_congr rfl fun x _ => by simpa using (card_fibA A' x).symm

theorem card_eq_sum_fibB {N L : ℕ} (B' : Finset (RowB N L)) :
    B'.card = ∑ i : Fin N, (fibB B' i).card := by
  rw [card_eq_sum_slice B']
  exact Finset.sum_congr rfl fun i _ => by simpa using (card_fibB B' i).symm

theorem card_fibA_le {N q HL : ℕ} (A' : Finset (RowA N q HL)) (x : Fin N → Fin q) :
    (fibA A' x).card ≤ HL := by
  simpa using Finset.card_le_univ (fibA A' x)

theorem card_fibB_le {N L : ℕ} (B' : Finset (RowB N L)) (i : Fin N) :
    (fibB B' i).card ≤ L := by
  simpa using Finset.card_le_univ (fibB B' i)

/-- The digit rows carrying a large fibre of `A'`. -/
noncomputable def bigRows {N q HL : ℕ} (A' : Finset (RowA N q HL)) (c : ℝ) : Finset (Fin N → Fin q) :=
  Finset.univ.filter (fun x => c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ))

/-- The basis indices carrying a large fibre of `B'`. -/
noncomputable def bigCols {N L : ℕ} (B' : Finset (RowB N L)) (c : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ))

theorem mem_bigRows {N q HL : ℕ} {A' : Finset (RowA N q HL)} {c : ℝ} {x : Fin N → Fin q} :
    x ∈ bigRows A' c ↔ c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ) := by
  simp [bigRows]

theorem mem_bigCols {N L : ℕ} {B' : Finset (RowB N L)} {c : ℝ} {i : Fin N} :
    i ∈ bigCols B' c ↔ c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ) := by
  simp [bigCols]

theorem sum_fibA_split {N q HL : ℕ} (A' : Finset (RowA N q HL)) {c : ℝ} (hc0 : 0 ≤ c) :
    ∑ x : Fin N → Fin q, ((fibA A' x).card : ℝ)
        ≤ ((bigRows A' c).card : ℝ) * (HL : ℝ) + (q : ℝ) ^ N * (c / 2 * (HL : ℝ)) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin N → Fin q)))
    (p := fun x => c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ))
    (f := fun x => ((fibA A' x).card : ℝ))
  have hbig : (Finset.univ : Finset (Fin N → Fin q)).filter
      (fun x => c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ)) = bigRows A' c := rfl
  rw [hbig] at hsplit
  have h1 : ∑ x ∈ bigRows A' c, ((fibA A' x).card : ℝ) ≤ ((bigRows A' c).card : ℝ) * (HL : ℝ) := by
    have hsum := Finset.sum_le_card_nsmul (s := bigRows A' c)
      (f := fun x => ((fibA A' x).card : ℝ)) (n := (HL : ℝ))
      (fun x _ => by exact_mod_cast card_fibA_le A' x)
    simpa [nsmul_eq_mul, mul_comm] using hsum
  have h2 : ∑ x ∈ (Finset.univ : Finset (Fin N → Fin q)).filter
      (fun x => ¬ (c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ))), ((fibA A' x).card : ℝ)
      ≤ (q : ℝ) ^ N * (c / 2 * (HL : ℝ)) := by
    have hsum := Finset.sum_le_card_nsmul
      (s := (Finset.univ : Finset (Fin N → Fin q)).filter
        (fun x => ¬ (c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ))))
      (f := fun x => ((fibA A' x).card : ℝ)) (n := c / 2 * (HL : ℝ))
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        have := not_le.mp hx.2
        linarith)
    have hcarduniv : ((Finset.univ : Finset (Fin N → Fin q)).card : ℝ) = (q : ℝ) ^ N := by
      rw [Finset.card_univ, Fintype.card_fun]
      simp
    have hstep : (((Finset.univ : Finset (Fin N → Fin q)).filter
        (fun x => ¬ (c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ)))).card : ℝ)
        * (c / 2 * (HL : ℝ))
        ≤ ((Finset.univ : Finset (Fin N → Fin q)).card : ℝ) * (c / 2 * (HL : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · exact_mod_cast Finset.card_filter_le _ _
      · have hHL0 : (0 : ℝ) ≤ (HL : ℝ) := by positivity
        exact mul_nonneg (by linarith : (0 : ℝ) ≤ c / 2) hHL0
    rw [hcarduniv] at hstep
    exact le_trans (by simpa [nsmul_eq_mul, mul_comm] using hsum) hstep
  rw [← hsplit]
  linarith [h1, h2]

theorem bigRows_card {N q HL : ℕ} {c : ℝ} (hc : 0 < c) (A' : Finset (RowA N q HL)) (hHL : 0 < HL)
    (hA : c * ((allA N q HL).card : ℝ) ≤ (A'.card : ℝ)) :
    c / 2 * ((q : ℝ) ^ N) ≤ ((bigRows A' c).card : ℝ) := by
  have hsum : (A'.card : ℝ) = ∑ x : Fin N → Fin q, ((fibA A' x).card : ℝ) := by
    rw [card_eq_sum_fibA A']
    push_cast
    ring
  have hcard : ((allA N q HL).card : ℝ) = (q : ℝ) ^ N * (HL : ℝ) := by
    rw [card_allA]
    push_cast
    ring
  have hup := sum_fibA_split A' (c := c) (le_of_lt hc)
  rw [hcard] at hA
  rw [hsum] at hA
  have hHLr : (0 : ℝ) < (HL : ℝ) := by exact_mod_cast hHL
  have hkey : (c / 2 * (q : ℝ) ^ N) * (HL : ℝ) ≤ ((bigRows A' c).card : ℝ) * (HL : ℝ) := by
    nlinarith [hA, hup]
  exact le_of_mul_le_mul_right hkey hHLr

theorem sum_fibB_split {N L : ℕ} (B' : Finset (RowB N L)) {c : ℝ} (hc0 : 0 ≤ c) :
    ∑ i : Fin N, ((fibB B' i).card : ℝ)
        ≤ ((bigCols B' c).card : ℝ) * (L : ℝ) + (N : ℝ) * (c / 2 * (L : ℝ)) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin N)))
    (p := fun i => c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ))
    (f := fun i => ((fibB B' i).card : ℝ))
  have hbig : (Finset.univ : Finset (Fin N)).filter
      (fun i => c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ)) = bigCols B' c := rfl
  rw [hbig] at hsplit
  have h1 : ∑ i ∈ bigCols B' c, ((fibB B' i).card : ℝ) ≤ ((bigCols B' c).card : ℝ) * (L : ℝ) := by
    have hsum := Finset.sum_le_card_nsmul (s := bigCols B' c)
      (f := fun i => ((fibB B' i).card : ℝ)) (n := (L : ℝ))
      (fun i _ => by exact_mod_cast card_fibB_le B' i)
    simpa [nsmul_eq_mul, mul_comm] using hsum
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin N)).filter
      (fun i => ¬ (c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ))), ((fibB B' i).card : ℝ)
      ≤ (N : ℝ) * (c / 2 * (L : ℝ)) := by
    have hsum := Finset.sum_le_card_nsmul
      (s := (Finset.univ : Finset (Fin N)).filter
        (fun i => ¬ (c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ))))
      (f := fun i => ((fibB B' i).card : ℝ)) (n := c / 2 * (L : ℝ))
      (fun i hi => by
        rw [Finset.mem_filter] at hi
        have := not_le.mp hi.2
        linarith)
    have hcarduniv : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hstep : (((Finset.univ : Finset (Fin N)).filter
        (fun i => ¬ (c / 2 * (L : ℝ) ≤ ((fibB B' i).card : ℝ)))).card : ℝ)
        * (c / 2 * (L : ℝ))
        ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) * (c / 2 * (L : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · exact_mod_cast Finset.card_filter_le _ _
      · have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
        exact mul_nonneg (by linarith : (0 : ℝ) ≤ c / 2) hL0
    rw [hcarduniv] at hstep
    exact le_trans (by simpa [nsmul_eq_mul, mul_comm] using hsum) hstep
  rw [← hsplit]
  linarith [h1, h2]

theorem bigCols_card {N L : ℕ} {c : ℝ} (hc : 0 < c) (B' : Finset (RowB N L)) (hL : 0 < L)
    (hB : c * ((allB N L).card : ℝ) ≤ (B'.card : ℝ)) :
    c / 2 * ((N : ℝ)) ≤ ((bigCols B' c).card : ℝ) := by
  have hsum : (B'.card : ℝ) = ∑ i : Fin N, ((fibB B' i).card : ℝ) := by
    rw [card_eq_sum_fibB B']
    push_cast
    ring
  have hcard : ((allB N L).card : ℝ) = (N : ℝ) * (L : ℝ) := by
    rw [card_allB]
    push_cast
    ring
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hup := sum_fibB_split B' (c := c) (L := L) (le_of_lt hc)
  rw [hcard] at hB
  rw [hsum] at hB
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hkey : (c / 2 * (N : ℝ)) * (L : ℝ) ≤ ((bigCols B' c).card : ℝ) * (L : ℝ) := by
    nlinarith [hB, hup]
  exact le_of_mul_le_mul_right hkey hLr

/-! ## The unrestricted rectangle sumset and its lower bound -/

/-- The unrestricted sumset of a rectangle of the two sets. -/
def fullRect {N q HL L : ℕ} (A' : Finset (RowA N q HL)) (B' : Finset (RowB N L)) :
    Finset (SumSp N) :=
  ((Finset.univ : Finset (Cell N q HL L)).filter
      (fun z => rowOf z ∈ A' ∧ colOf z ∈ B')).image cellSum

theorem mem_fullRect {N q HL L : ℕ} {A' : Finset (RowA N q HL)} {B' : Finset (RowB N L)}
    {s : SumSp N} :
    s ∈ fullRect A' B' ↔ ∃ (x : Fin N → Fin q) (u : Fin HL) (i : Fin N) (v : Fin L),
      (x, u) ∈ A' ∧ (i, v) ∈ B' ∧ (addE x i, u.val + v.val) = s := by
  rw [fullRect, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzs⟩
    obtain ⟨-, hcond⟩ := Finset.mem_filter.mp hz
    obtain ⟨hrow, hcol⟩ := hcond
    exact ⟨z.1.1, z.2.1, z.1.2, z.2.2, hrow, hcol, hzs⟩
  · rintro ⟨x, u, i, v, hx, hv, hs⟩
    exact ⟨((x, i), (u, v)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hv⟩, hs⟩

theorem card_eq_sum_slice_image {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : Finset (α × β)) :
    W.card = ∑ a ∈ W.image Prod.fst, (W.filter (fun w => w.1 = a)).card :=
  Finset.card_eq_sum_card_fiberwise (fun _ hx => Finset.mem_image_of_mem Prod.fst hx)

theorem fibA_large {N q HL : ℕ} {c : ℝ} {A' : Finset (RowA N q HL)} {x : Fin N → Fin q}
    (hx : x ∈ bigRows A' c) : c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ) :=
  mem_bigRows.mp hx

theorem fibA_nonempty {N q HL : ℕ} {c : ℝ} (hc : 0 < c) (hHL : 0 < HL)
    {A' : Finset (RowA N q HL)} {x : Fin N → Fin q} (hx : x ∈ bigRows A' c) :
    (fibA A' x).Nonempty := by
  have hpos : 0 < c / 2 * (HL : ℝ) := by
    have hHLr : (0 : ℝ) < (HL : ℝ) := by exact_mod_cast hHL
    nlinarith
  have hge := fibA_large hx
  have hcard : 0 < (fibA A' x).card := by
    have : (0 : ℝ) < ((fibA A' x).card : ℝ) := lt_of_lt_of_le hpos hge
    exact_mod_cast this
  exact Finset.card_pos.mp hcard

theorem fibB_nonempty {N L : ℕ} {c : ℝ} (hc : 0 < c) (hL : 0 < L)
    {B' : Finset (RowB N L)} {i : Fin N} (hi : i ∈ bigCols B' c) :
    (fibB B' i).Nonempty := by
  have hpos : 0 < c / 2 * (L : ℝ) := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hge := mem_bigCols.mp hi
  have hcard : 0 < (fibB B' i).card := by
    have : (0 : ℝ) < ((fibB B' i).card : ℝ) := lt_of_lt_of_le hpos hge
    exact_mod_cast this
  exact Finset.card_pos.mp hcard

/-- The slice of the full rectangle sumset over one digit sum has at least `c/2 * HL` points. -/
theorem slice_lower {N q HL L : ℕ} {c : ℝ} (hc : 0 < c) (hL : 0 < L)
    {A' : Finset (RowA N q HL)} {B' : Finset (RowB N L)} {x : Fin N → Fin q} {i : Fin N}
    (hx : x ∈ bigRows A' c) (hi : i ∈ bigCols B' c) :
    c / 2 * (HL : ℝ)
      ≤ ((fullRect A' B').filter (fun w => w.1 = addE x i)).card := by
  have hU := fibA_large hx
  obtain ⟨v₀, hv₀⟩ := fibB_nonempty hc hL hi
  have hinj : ∀ u ∈ fibA A' x, ∀ u' ∈ fibA A' x,
      ((addE x i, u.val + v₀.val) : SumSp N) = (addE x i, u'.val + v₀.val) → u = u' := by
    intro u _ u' _ h
    have h2 := congrArg Prod.snd h
    simp only at h2
    exact Fin.ext (by omega)
  have hsub : (fibA A' x).image (fun u => (addE x i, u.val + v₀.val))
      ⊆ (fullRect A' B').filter (fun w => w.1 = addE x i) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_filter.mpr ⟨?_, rfl⟩
    exact mem_fullRect.mpr ⟨x, u, i, v₀, mem_fibA.mp hu, mem_fibB.mp hv₀, rfl⟩
  have hcard : ((fibA A' x).image (fun u => (addE x i, u.val + v₀.val))).card
      = (fibA A' x).card := Finset.card_image_of_injOn hinj
  calc c / 2 * (HL : ℝ) ≤ ((fibA A' x).card : ℝ) := hU
    _ = (((fibA A' x).image (fun u => (addE x i, u.val + v₀.val))).card : ℝ) := by rw [hcard]
    _ ≤ ((fullRect A' B').filter (fun w => w.1 = addE x i)).card := by
      exact_mod_cast Finset.card_le_card hsub

theorem fullRect_lower {m q HL L : ℕ} (hq : 2 ≤ q) (hHL : 1 ≤ HL) (hL : 1 ≤ L)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (A' : Finset (RowA (m + 1 + 1) q HL)) (B' : Finset (RowB (m + 1 + 1) L))
    (hA : c * ((allA (m + 1 + 1) q HL).card : ℝ) ≤ (A'.card : ℝ))
    (hB : c * ((allB (m + 1 + 1) L).card : ℝ) ≤ (B'.card : ℝ)) :
    (c ^ 4 / 512) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))
        * ((allA (m + 1 + 1) q HL).card : ℝ)
      ≤ ((fullRect A' B').card : ℝ) := by
  classical
  set P := bigRows A' c with hP
  set Q := bigCols B' c with hQ
  have hHLpos : 0 < HL := by omega
  have hLpos : 0 < L := by omega
  have hPc : c / 2 * ((q : ℝ) ^ (m + 1 + 1)) ≤ (P.card : ℝ) :=
    bigRows_card hc0 A' hHLpos hA
  have hQc : c / 2 * (((m + 1 + 1 : ℕ)) : ℝ) ≤ (Q.card : ℝ) :=
    bigCols_card hc0 B' hLpos hB
  have hbase := lower_bound (m := m) (q := q) hq (c := c / 2) (by linarith) (by linarith) P Q hPc hQc
  set PS := fullSum P Q with hPSdef
  have hwit : ∀ s ∈ PS, ∃ p ∈ P.product Q, addE p.1 p.2 = s := by
    intro s hs
    rw [hPSdef, fullSum, Finset.mem_image] at hs
    exact hs
  have hslice : ∀ s ∈ PS, c / 2 * (HL : ℝ)
      ≤ (((fullRect A' B').filter (fun w => w.1 = s)).card : ℝ) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := hwit s hs
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp
    exact slice_lower hc0 hLpos hp.1 hp.2
  have hPScard : (PS.card : ℝ) * (c / 2 * (HL : ℝ))
      ≤ ∑ s ∈ PS, (((fullRect A' B').filter (fun w => w.1 = s)).card : ℝ) := by
    have hconst : ((PS.card : ℝ) * (c / 2 * (HL : ℝ)))
        = ∑ s ∈ PS, (c / 2 * (HL : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum hslice
  have hPSub : PS ⊆ (fullRect A' B').image Prod.fst := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := hwit s hs
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp
    obtain ⟨u₀, hu₀⟩ := fibA_nonempty hc0 hHLpos hp.1
    obtain ⟨v₀, hv₀⟩ := fibB_nonempty hc0 hLpos hp.2
    refine Finset.mem_image.mpr ⟨(addE p.1 p.2, u₀.val + v₀.val), ?_, rfl⟩
    exact mem_fullRect.mpr ⟨p.1, u₀, p.2, v₀, mem_fibA.mp hu₀, mem_fibB.mp hv₀, rfl⟩
  have hfull : ((fullRect A' B').card : ℝ)
      = ∑ s ∈ (fullRect A' B').image Prod.fst,
          (((fullRect A' B').filter (fun w => w.1 = s)).card : ℝ) := by
    rw [card_eq_sum_slice_image (fullRect A' B')]
    push_cast
    ring
  have hsumle : ∑ s ∈ PS, (((fullRect A' B').filter (fun w => w.1 = s)).card : ℝ)
      ≤ ((fullRect A' B').card : ℝ) := by
    rw [hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg hPSub (fun s _ _ => by positivity)
  have hstack : (c / 2 * (HL : ℝ)) * ((c / 2) ^ 3 / 32 * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))
      * (q : ℝ) ^ (m + 1 + 1))
      ≤ ((fullRect A' B').card : ℝ) := by
    have hHLnn : (0 : ℝ) ≤ c / 2 * (HL : ℝ) := by
      have : (0 : ℝ) ≤ (HL : ℝ) := by positivity
      nlinarith
    have h1 : (c / 2 * (HL : ℝ)) * ((c / 2) ^ 3 / 32 * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))
        * (q : ℝ) ^ (m + 1 + 1)) ≤ (c / 2 * (HL : ℝ)) * (PS.card : ℝ) :=
      mul_le_mul_of_nonneg_left hbase hHLnn
    have h2 : (c / 2 * (HL : ℝ)) * (PS.card : ℝ) ≤ ((fullRect A' B').card : ℝ) := by
      have h3 : (c / 2 * (HL : ℝ)) * (PS.card : ℝ)
          = (PS.card : ℝ) * (c / 2 * (HL : ℝ)) := by ring
      rw [h3]
      exact le_trans hPScard hsumle
    exact le_trans h1 h2
  have hcardA : ((allA (m + 1 + 1) q HL).card : ℝ) = (q : ℝ) ^ (m + 1 + 1) * (HL : ℝ) := by
    rw [card_allA]
    push_cast
    ring
  rw [hcardA]
  have hfin : (c ^ 4 / 512) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))
      * ((q : ℝ) ^ (m + 1 + 1) * (HL : ℝ))
      = (c / 2 * (HL : ℝ)) * ((c / 2) ^ 3 / 32
        * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1)) := by
    ring
  rw [hfin]
  exact hstack

/-! ## Density of the refined graph and the negative answer at a slow aspect ratio -/

theorem density_ge {m q H L : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H) (hL : 1 ≤ L) {δ : ℝ}
    (hδ : δ ≤ (1 - 1 / (q : ℝ)) * (1 - 1 / (H : ℝ))) :
    δ * ((allA (m + 1 + 1) q (H * L)).card : ℝ) * ((allB (m + 1 + 1) L).card : ℝ)
      ≤ ((edges (m + 1 + 1) q (H * L) L).card : ℝ) := by
  have hLHL : L ≤ H * L := by
    have h1 : 1 * L ≤ H * L := Nat.mul_le_mul_right L hH
    simpa using h1
  have hcard := card_edges_ge (N := m + 1 + 1) (q := q) (HL := H * L) (L := L) hLHL
  rw [card_graphPairs_univ (m := m + 1) (q := q) hq] at hcard
  have hsub : H * L - L = (H - 1) * L := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hsub] at hcard
  have hcast : (((m + 1 + 1) * (q - 1) * q ^ (m + 1) * ((H - 1) * L * L) : ℕ) : ℝ)
      ≤ ((edges (m + 1 + 1) q (H * L) L).card : ℝ) := by
    exact_mod_cast hcard
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hH0 : (0 : ℝ) < (H : ℝ) := by linarith
  have hkey : δ * ((q : ℝ) * (H : ℝ)) ≤ ((q : ℝ) - 1) * ((H : ℝ) - 1) := by
    have hexp : (1 - 1 / (q : ℝ)) * (1 - 1 / (H : ℝ))
        = ((q : ℝ) - 1) / (q : ℝ) * (((H : ℝ) - 1) / (H : ℝ)) := by
      field_simp
    rw [hexp] at hδ
    rw [div_mul_div_comm, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * (H : ℝ))] at hδ
    linarith
  have hAm : ((allA (m + 1 + 1) q (H * L)).card : ℝ) = (q : ℝ) ^ (m + 1 + 1) * ((H * L : ℕ) : ℝ) := by
    rw [card_allA]
    push_cast
    ring
  have hBm : ((allB (m + 1 + 1) L).card : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) * (L : ℝ) := by
    rw [card_allB]
    push_cast
    ring
  rw [hAm, hBm]
  have hpw : (q : ℝ) ^ (m + 1 + 1) = (q : ℝ) ^ (m + 1) * (q : ℝ) := pow_succ _ _
  have hMnn : (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by positivity
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have hqpow : (0 : ℝ) < (q : ℝ) ^ (m + 1) := pow_pos hq0 _
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  have hHsub : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.cast_sub hH]
    norm_num
  push_cast at hcast
  rw [hqsub, hHsub] at hcast
  have hLHc : ((H * L : ℕ) : ℝ) = (H : ℝ) * (L : ℝ) := by push_cast; ring
  rw [hLHc, hpw]
  have hMcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m : ℝ) + 1 + 1) := by push_cast; ring
  rw [hMcast]
  have hmul : δ * (q : ℝ) * (H : ℝ) * ((m : ℝ) + 1 + 1) * (q : ℝ) ^ (m + 1) * (L : ℝ)
        * (L : ℝ)
      ≤ ((q : ℝ) - 1) * ((H : ℝ) - 1) * ((m : ℝ) + 1 + 1) * (q : ℝ) ^ (m + 1)
        * (L : ℝ) * (L : ℝ) := by
    have hnn : 0 ≤ ((m : ℝ) + 1 + 1) * (q : ℝ) ^ (m + 1) * (L : ℝ) * (L : ℝ) := by
      positivity
    have h := mul_le_mul_of_nonneg_right hkey hnn
    nlinarith [h]
  nlinarith [hcast, hmul, hMnn, hLnn, hqpow]

theorem prodSum_card_lt_hl {m q H L : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H) (hL : 1 ≤ L) :
    (prodSum (m + 1 + 1) q (H * L) L).card < (allA (m + 1 + 1) q (H * L)).card := by
  have hLHL : L ≤ H * L := by
    have h1 : 1 * L ≤ H * L := Nat.mul_le_mul_right L hH
    simpa using h1
  have hpos : 0 < H * L := Nat.mul_pos (by omega) (by omega)
  exact prodSum_card_lt hq hL (by omega)

theorem card_allB_le_allA {m q H L : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H) (_hL : 1 ≤ L) :
    (allB (m + 1 + 1) L).card ≤ (allA (m + 1 + 1) q (H * L)).card := by
  rw [card_allB, card_allA]
  have h1 : m + 1 + 1 ≤ q ^ (m + 1 + 1) := by
    have h2 : m + 1 + 1 ≤ 2 ^ (m + 1 + 1) := by
      have h3 : 0 < m + 1 + 1 := by omega
      exact le_of_lt Nat.lt_two_pow_self
    exact le_trans h2 (Nat.pow_le_pow_left hq _)
  calc (m + 1 + 1) * L = (m + 1 + 1) * (1 * L) := by rw [Nat.one_mul]
    _ ≤ q ^ (m + 1 + 1) * (H * L) := Nat.mul_le_mul h1 (Nat.mul_le_mul_right L hH)

/-- **The negative answer at an arbitrarily slowly unbounded aspect ratio.**  For every `0 < δ < 1`,
every retention `c ∈ (0,1]`, every proposed constant `C` and every function diverging to infinity,
there are side lengths and a graph of density at least `δ` whose restricted sumset is strictly smaller
than `|A|`, for which every rectangle of relative size at least `c` has full sumset larger than
`C|A|`, and whose aspect ratio is at most the prescribed diverging function of `|B|`. -/
theorem aspect_ratio_failure_divergent (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c C : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (K : ℕ)
    (ω : ℕ → ℕ) (hω : ∀ K : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ ω N) :
    ∃ m q H L : ℕ, 2 ≤ q ∧ 1 ≤ H ∧ 1 ≤ L
      ∧ δ * ((allA (m + 1 + 1) q (H * L)).card : ℝ) * ((allB (m + 1 + 1) L).card : ℝ)
          ≤ ((edges (m + 1 + 1) q (H * L) L).card : ℝ)
      ∧ (prodSum (m + 1 + 1) q (H * L) L).card < (allA (m + 1 + 1) q (H * L)).card
      ∧ (∀ (A' : Finset (RowA (m + 1 + 1) q (H * L))) (B' : Finset (RowB (m + 1 + 1) L)),
            c * ((allA (m + 1 + 1) q (H * L)).card : ℝ) ≤ (A'.card : ℝ) →
            c * ((allB (m + 1 + 1) L).card : ℝ) ≤ (B'.card : ℝ) →
            C * ((allA (m + 1 + 1) q (H * L)).card : ℝ) < ((fullRect A' B').card : ℝ))
      ∧ K * (allB (m + 1 + 1) L).card < (allA (m + 1 + 1) q (H * L)).card
      ∧ (allA (m + 1 + 1) q (H * L)).card ≤ ω ((allB (m + 1 + 1) L).card) * (allB (m + 1 + 1) L).card
      ∧ (allB (m + 1 + 1) L).card ≤ (allA (m + 1 + 1) q (H * L)).card := by
  classical
  have hδpos : (0 : ℝ) < 1 - δ := by linarith
  obtain ⟨q, hq⟩ := exists_nat_ge (2 / (1 - δ))
  obtain ⟨H, hHmax⟩ := exists_nat_ge (max ((1 + δ) / (1 - δ)) (K : ℝ))
  have hH : (1 + δ) / (1 - δ) ≤ (H : ℝ) := (le_max_left _ _).trans hHmax
  have hHK : (K : ℝ) ≤ (H : ℝ) := (le_max_right _ _).trans hHmax
  have hq2 : 2 ≤ q := by
    have h1 : (2 : ℝ) ≤ (q : ℝ) := by
      have h2 : (2 : ℝ) ≤ 2 / (1 - δ) := by
        rw [le_div_iff₀ hδpos]
        nlinarith
      linarith
    exact_mod_cast h1
  have hH1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by
      have h2 : (1 : ℝ) ≤ (1 + δ) / (1 - δ) := by
        rw [le_div_iff₀ hδpos]
        linarith
      linarith
    exact_mod_cast h1
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) < 2 := by norm_num
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hH0 : (0 : ℝ) < (H : ℝ) := by
    have h2 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  have hδq : 1 - 1 / (q : ℝ) ≥ (1 + δ) / 2 := by
    have hh : 2 ≤ (q : ℝ) * (1 - δ) := by
      have h := hq
      rw [div_le_iff₀ hδpos] at h
      linarith [h]
    have h1 : 1 / (q : ℝ) ≤ (1 - δ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div, div_le_iff₀ hq0]
      linarith [hh]
    linarith
  have hδH : 1 - 1 / (H : ℝ) ≥ 2 * δ / (1 + δ) := by
    have hh : (1 + δ) ≤ (H : ℝ) * (1 - δ) := by
      have h := hH
      rw [div_le_iff₀ hδpos] at h
      linarith [h]
    have hpos1 : (0 : ℝ) < 1 + δ := by linarith
    have h1 : 1 / (H : ℝ) ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ hpos1, div_mul_eq_mul_div, div_le_iff₀ hH0]
      linarith [hh]
    have h2 : 2 * δ / (1 + δ) = 1 - (1 - δ) / (1 + δ) := by
      field_simp
      ring
    rw [h2]
    linarith
  have hdens : δ ≤ (1 - 1 / (q : ℝ)) * (1 - 1 / (H : ℝ)) := by
    have hpos1 : (0 : ℝ) < 1 + δ := by linarith
    have h1 : (1 + δ) / 2 * (2 * δ / (1 + δ)) = δ := by
      field_simp
    have h2 : (0 : ℝ) ≤ 2 * δ / (1 + δ) := by positivity
    have h3 : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by linarith [hδq, hδ0]
    have h4 := mul_le_mul hδq hδH h2 h3
    linarith [h1, h4]
  obtain ⟨m, hm⟩ := exists_nat_ge (512 * C / c ^ 4 * (q : ℝ))
  have hbig : C < (c ^ 4 / 512) * (1 + (((m + 1 + 1 : ℕ)) : ℝ) / (q : ℝ)) := by
    have hc4 : (0 : ℝ) < c ^ 4 := by positivity
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    have hmc : 512 * C / c ^ 4 * (q : ℝ) ≤ ((m : ℝ) + 1 + 1) := by
      have h1 : 512 * C / c ^ 4 * (q : ℝ) ≤ (m : ℝ) := by
        have h2 : 512 * C / c ^ 4 * (q : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm
        exact h2
      linarith
    have hstep : 512 * C / c ^ 4 ≤ (((m + 1 + 1 : ℕ)) : ℝ) / (q : ℝ) := by
      have hcast : (((m + 1 + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 + 1 := by push_cast; ring
      rw [hcast, le_div_iff₀ hq0]
      linarith [hmc]
    have heq : (c ^ 4 / 512) * (512 * C / c ^ 4) = C := by
      field_simp
    have hposc : (0 : ℝ) < c ^ 4 / 512 := by positivity
    have hmono : (c ^ 4 / 512) * (512 * C / c ^ 4)
        ≤ (c ^ 4 / 512) * (1 + (((m + 1 + 1 : ℕ)) : ℝ) / (q : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hposc)
      linarith [hstep]
    have hdiff : (0 : ℝ) < (c ^ 4 / 512) * ((((m + 1 + 1 : ℕ)) : ℝ) / (q : ℝ)) := by
      have h1 : (0 : ℝ) < (((m + 1 + 1 : ℕ)) : ℝ) := by
        have h2 : 0 < m + 1 + 1 := by omega
        exact_mod_cast h2
      positivity
    nlinarith [heq, hmono, hdiff]
  obtain ⟨N₀, hN₀⟩ := hω (q ^ (m + 1 + 1) * H)
  refine ⟨m, q, H, max 1 N₀, hq2, hH1, le_max_left 1 N₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact density_ge hq2 hH1 (le_max_left 1 N₀) hdens
  · exact prodSum_card_lt_hl hq2 hH1 (le_max_left 1 N₀)
  · intro A' B' hA hB
    have hbound := fullRect_lower (m := m) (q := q) (HL := H * max 1 N₀) (L := max 1 N₀)
      hq2 (by
        have h1 : 0 < H := by omega
        have h2 : 0 < max 1 N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀)
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_lt (Nat.mul_pos h1 h2)))
      (le_max_left 1 N₀) hc0 hc1 A' B' hA hB
    have hlt : C * ((allA (m + 1 + 1) q (H * max 1 N₀)).card : ℝ)
        < (c ^ 4 / 512) * (1 + (((m + 1 + 1 : ℕ)) : ℝ) / (q : ℝ))
          * ((allA (m + 1 + 1) q (H * max 1 N₀)).card : ℝ) := by
      have hpos : (0 : ℝ) < ((allA (m + 1 + 1) q (H * max 1 N₀)).card : ℝ) := by
        rw [card_allA]
        push_cast
        positivity
      nlinarith [hbig, hpos]
    linarith [hbound, hlt]
  · rw [card_allA, card_allB]
    have hpow : (m + 1 + 1) < q ^ (m + 1 + 1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq2 (m + 1 + 1))
    have hKH : K ≤ H := by exact_mod_cast hHK
    calc
      K * ((m + 1 + 1) * max 1 N₀) ≤ H * ((m + 1 + 1) * max 1 N₀) :=
        Nat.mul_le_mul_right _ hKH
      _ = (m + 1 + 1) * (H * max 1 N₀) := by ring
      _ < q ^ (m + 1 + 1) * (H * max 1 N₀) :=
        Nat.mul_lt_mul_of_pos_right hpow (by positivity)
  · show (allA (m + 1 + 1) q (H * max 1 N₀)).card
      ≤ ω ((allB (m + 1 + 1) (max 1 N₀)).card) * (allB (m + 1 + 1) (max 1 N₀)).card
    have hge : q ^ (m + 1 + 1) * H ≤ ω ((m + 1 + 1) * max 1 N₀) := by
      refine hN₀ _ ?_
      have h1 : (1 : ℕ) ≤ max 1 N₀ := le_max_left 1 N₀
      calc N₀ ≤ max 1 N₀ := le_max_right 1 N₀
        _ ≤ (m + 1 + 1) * max 1 N₀ := by
            have h2 : 1 * max 1 N₀ ≤ (m + 1 + 1) * max 1 N₀ :=
              Nat.mul_le_mul_right _ (by omega)
            simp
    have hcardA : (allA (m + 1 + 1) q (H * max 1 N₀)).card = q ^ (m + 1 + 1) * (H * max 1 N₀) :=
      card_allA _ _ _
    have hcardB : (allB (m + 1 + 1) (max 1 N₀)).card = (m + 1 + 1) * max 1 N₀ := card_allB _ _
    rw [hcardA, hcardB]
    calc q ^ (m + 1 + 1) * (H * max 1 N₀)
        = q ^ (m + 1 + 1) * H * max 1 N₀ := by ring
      _ ≤ ω ((m + 1 + 1) * max 1 N₀) * max 1 N₀ := Nat.mul_le_mul_right _ hge
      _ ≤ ω ((m + 1 + 1) * max 1 N₀) * ((m + 1 + 1) * max 1 N₀) := by
          have h1 : (1 : ℕ) ≤ m + 1 + 1 := by omega
          have h2 : max 1 N₀ ≤ (m + 1 + 1) * max 1 N₀ := by
            have h3 : 1 * max 1 N₀ ≤ (m + 1 + 1) * max 1 N₀ := Nat.mul_le_mul_right _ h1
            simp
          exact Nat.mul_le_mul_left _ h2
  · exact card_allB_le_allA hq2 hH1 (le_max_left 1 N₀)

theorem aspect_ratio_failure (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c C : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ω : ℕ → ℕ) (hω : ∀ K : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ ω N) :
    ∃ m q H L : ℕ, 2 ≤ q ∧ 1 ≤ H ∧ 1 ≤ L
      ∧ δ * ((allA (m + 1 + 1) q (H * L)).card : ℝ) * ((allB (m + 1 + 1) L).card : ℝ)
          ≤ ((edges (m + 1 + 1) q (H * L) L).card : ℝ)
      ∧ (prodSum (m + 1 + 1) q (H * L) L).card < (allA (m + 1 + 1) q (H * L)).card
      ∧ (∀ (A' : Finset (RowA (m + 1 + 1) q (H * L))) (B' : Finset (RowB (m + 1 + 1) L)),
            c * ((allA (m + 1 + 1) q (H * L)).card : ℝ) ≤ (A'.card : ℝ) →
            c * ((allB (m + 1 + 1) L).card : ℝ) ≤ (B'.card : ℝ) →
            C * ((allA (m + 1 + 1) q (H * L)).card : ℝ) < ((fullRect A' B').card : ℝ))
      ∧ (allA (m + 1 + 1) q (H * L)).card ≤ ω ((allB (m + 1 + 1) L).card) * (allB (m + 1 + 1) L).card
      ∧ (allB (m + 1 + 1) L).card ≤ (allA (m + 1 + 1) q (H * L)).card := by
  obtain ⟨m, q, H, L, hq, hH, hL, hden, hprod, hrect, hK, hω', hBA⟩ :=
    aspect_ratio_failure_divergent δ hδ0 hδ1 c C hc0 hc1 0 ω hω
  exact ⟨m, q, H, L, hq, hH, hL, hden, hprod, hrect, hω', hBA⟩

end KiwiLean.S0369

#print axioms KiwiLean.S0369.aspect_ratio_failure_divergent

#print axioms KiwiLean.S0369.card_allA
#print axioms KiwiLean.S0369.card_allB
#print axioms KiwiLean.S0369.card_edges_ge
#print axioms KiwiLean.S0369.card_prodSum
#print axioms KiwiLean.S0369.prodSum_card_lt
#print axioms KiwiLean.S0369.bigRows_card
#print axioms KiwiLean.S0369.bigCols_card
#print axioms KiwiLean.S0369.slice_lower
#print axioms KiwiLean.S0369.fullRect_lower
#print axioms KiwiLean.S0369.density_ge
#print axioms KiwiLean.S0369.aspect_ratio_failure
