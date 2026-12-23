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

end KiwiLean.S0369
