module

public import KiwiLean.P5a.Query
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic supply of discrete query cells

Take consecutive rows in the middle half of a grid interval. In each row use
consecutive ranks starting at the floor of the profile center. Both counts are
independent of all signs. The locations only use signs from earlier rounds.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

variable {k m j l b : ℕ} {δ : ℝ} {σ τ : Signs}

noncomputable section

def rows (k j : ℕ) : ℕ := ⌊(k : ℝ) * width j / 2⌋₊

def ranks (m : ℕ) (δ : ℝ) (j : ℕ) : ℕ := ⌊(m : ℝ) * δ * width j / 10⌋₊

/-- Row indices start at zero. The actual coordinate is the right endpoint. -/
def row (k j l : ℕ) (a : Fin (rows k j)) : ℕ :=
  ⌊(left j l + width j / 4) * k⌋₊ + a.val

def rankStart (σ : Signs) (k m : ℕ) (δ : ℝ) (j r : ℕ) : ℕ :=
  ⌊(m : ℝ) * profile σ δ j (((r : ℝ) + 1) / k)⌋₊

/-- The rows and their ranks form a rectangle of indices, shifted by a
different amount in each row. -/
def rectangle (σ : Signs) (k m : ℕ) (δ : ℝ) (j l : ℕ) :
    Fin (rows k j) × Fin (ranks m δ j) ↪ ℕ × ℕ where
  toFun v := (row k j l v.1, rankStart σ k m δ j (row k j l v.1) + v.2.val)
  inj' := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    simp only [Prod.mk.injEq] at h
    have ha : a = a' := Fin.ext (Nat.add_left_cancel h.1)
    subst a'
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h.2))

end

theorem rectangle_congr (he : ∀ r < j, ∀ c, σ r c = τ r c) :
    rectangle σ k m δ j l = rectangle τ k m δ j l := by
  have h (x : ℝ) : profile σ δ j x = profile τ δ j x :=
    profile_congr (fun r hr => he r hr _)
  ext v <;> simp [rectangle, rankStart, h]

theorem row_middle (a : Fin (rows k j)) (hk : 0 < k) :
    middle j l (((row k j l a : ℝ) + 1) / k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw := width_pos j
  have hp := left_nonneg j l
  have h₁ := Nat.lt_floor_add_one ((left j l + width j / 4) * k)
  have h₂ := Nat.floor_le (show 0 ≤ (left j l + width j / 4) * k by positivity)
  have ha : (a.val : ℝ) + 1 ≤ (rows k j : ℝ) := by exact_mod_cast a.isLt
  have h₃ := ha.trans (Nat.floor_le (by positivity : 0 ≤ (k : ℝ) * width j / 2))
  rw [middle, row, Nat.cast_add, le_div_iff₀ hk', div_le_iff₀ hk']
  constructor <;> linarith only [h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) a.val]

theorem rectangle_mem (σ : Signs) (hk : 0 < k) (hkm : k ≤ m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) (hcut : 100 ≤ (k : ℝ) * δ * width j)
    (hl : l < 16^j) (v : Fin (rows k j) × Fin (ranks m δ j)) :
    let t := rectangle σ k m δ j l v
    t.1 < k ∧ 0 < t.2 ∧ t.2 ≤ 2 * m ∧
      band σ m δ j l (((t.1 : ℝ) + 1) / k) t.2 := by
  let r := row k j l v.1
  let x := ((r : ℝ) + 1) / k
  let z := rankStart σ k m δ j r + v.2.val
  change r < k ∧ 0 < z ∧ z ≤ 2 * m ∧ band σ m δ j l x z
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hk.trans_le hkm
  have hw := width_pos j
  have hx : middle j l x := row_middle _ hk
  have hx' : x ≤ 1 := by linarith [hx.upper hl]
  have hr : r < k := by
    have hr' : (r : ℝ) + 1 ≤ k := by simpa using (div_le_iff₀ hk').mp hx'
    exact_mod_cast hr'
  have hs' : 2 * δ * j ≤ 1 / 2 := by rw [Nat.cast_succ] at hs; linarith
  have hp : 0 ≤ profile σ δ j x := by linarith [(profile_bounds σ hd.le hs' hx.nonneg hx').1]
  have hrad : 100 ≤ (m : ℝ) * δ * width j :=
    hcut.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hkm) hd.le) hw.le)
  have hb : band σ m δ j l x z := by
    refine ⟨hl, hx, abs_le.mpr ?_⟩
    have h₁ := Nat.floor_le (mul_nonneg hm'.le hp)
    have h₂ := Nat.lt_floor_add_one ((m : ℝ) * profile σ δ j x)
    have h₃ : (v.2.val : ℝ) ≤ (m : ℝ) * δ * width j / 10 :=
      (Nat.cast_le.mpr v.2.isLt.le).trans (Nat.floor_le (by positivity))
    rw [show (z : ℝ) = ↑⌊(m : ℝ) * profile σ δ j x⌋₊ + (v.2.val : ℝ) from Nat.cast_add _ _]
    constructor <;> linarith only [h₁, h₂, h₃, hrad, Nat.cast_nonneg (α := ℝ) v.2.val]
  obtain ⟨hz, hz'⟩ := hb.rank_bounds hm' hd hs
  exact ⟨hr, by exact_mod_cast hz, by exact_mod_cast hz', hb⟩

/-- Floor losses cost at most one row and one rank per row. The cutoff
guarantees at least `2ku/5` rows and `mδu/12` ranks per row. -/
theorem rectangle_size (hkm : k ≤ m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) (hcut : 100 ≤ (k : ℝ) * δ * width j) :
    (k : ℝ) * m * δ * (width j)^2 / 30 ≤ ↑(rows k j * ranks m δ j : ℕ) := by
  have hw := width_pos j
  have hrad : 100 ≤ (m : ℝ) * δ * width j :=
    hcut.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hkm) hd.le) hw.le)
  have hδ : δ ≤ 1 := by
    rw [Nat.cast_succ] at hs
    linarith [mul_nonneg hd.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hrow : 2 * (k : ℝ) * width j / 5 ≤ (rows k j : ℝ) := by
    unfold rows
    have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (k : ℝ) * width j by positivity)
    linarith only [h, hcut, Nat.lt_floor_add_one ((k : ℝ) * width j / 2)]
  have hrank : (m : ℝ) * δ * width j / 12 ≤ (ranks m δ j : ℝ) := by
    unfold ranks
    linarith only [hrad, Nat.lt_floor_add_one ((m : ℝ) * δ * width j / 10)]
  rw [Nat.cast_mul]
  convert mul_le_mul hrow hrank (by positivity) (Nat.cast_nonneg _) using 1
  ring

/-- Keep an initial segment of a fixed enumeration of the rectangle. The
enumeration does not depend on any query answers. -/
noncomputable def trim (σ : Signs) (k m : ℕ) (δ : ℝ) (j l : ℕ)
    (hsize : b ≤ rows k j * ranks m δ j) : Fin b ↪ ℕ × ℕ :=
  ((Fin.castLEEmb hsize).trans finProdFinEquiv.symm.toEmbedding).trans (rectangle σ k m δ j l)

theorem trim_congr (he : ∀ r < j, ∀ c, σ r c = τ r c) (hsize : b ≤ rows k j * ranks m δ j) :
    trim σ k m δ j l hsize = trim τ k m δ j l hsize := by
  rw [trim, trim, rectangle_congr he]

theorem trim_mem (σ : Signs) (hk : 0 < k) (hkm : k ≤ m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) (hcut : 100 ≤ (k : ℝ) * δ * width j)
    (hl : l < 16^j) (hsize : b ≤ rows k j * ranks m δ j) (i : Fin b) :
    let t := trim σ k m δ j l hsize i
    t.1 < k ∧ 0 < t.2 ∧ t.2 ≤ 2 * m ∧
      band σ m δ j l (((t.1 : ℝ) + 1) / k) t.2 :=
  rectangle_mem σ hk hkm hd hs hcut hl (finProdFinEquiv.symm (Fin.castLEEmb hsize i))

/-- Each discrete band admits any prescribed number of distinct ranks up to
the stated deterministic bound. The row index starts at zero and the rank at one. -/
theorem exists_band_embedding (σ : Signs) (hk : 0 < k) (hkm : k ≤ m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) (hcut : 100 ≤ (k : ℝ) * δ * width j)
    (hl : l < 16^j) (hb : (b : ℝ) ≤ (k : ℝ) * m * δ * (width j)^2 / 100) :
    ∃ e : Fin b ↪ ℕ × ℕ, ∀ i, (e i).1 < k ∧ 0 < (e i).2 ∧ (e i).2 ≤ 2 * m ∧
      band σ m δ j l ((((e i).1 : ℝ) + 1) / k) (e i).2 := by
  have hsize : b ≤ rows k j * ranks m δ j := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hw := width_pos j
    exact hb.trans ((div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by norm_num : (30 : ℝ) ≤ 100)).trans (rectangle_size hkm hd hs hcut))
  exact ⟨trim σ k m δ j l hsize, trim_mem σ hk hkm hd hs hcut hl hsize⟩

open Finset

/-- All discrete cells of a query, before trimming. -/
noncomputable def cells (σ : Signs) (k m : ℕ) (δ : ℝ) (j l : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range k) ×ˢ (Icc 1 (2 * m))).filter
    (fun t => band σ m δ j l (((t.1 : ℝ) + 1) / k) t.2)

theorem mem_cells {t : ℕ × ℕ} :
    t ∈ cells σ k m δ j l ↔ t.1 < k ∧ 0 < t.2 ∧ t.2 ≤ 2 * m ∧
      band σ m δ j l (((t.1 : ℝ) + 1) / k) t.2 := by
  simp only [cells, mem_filter, mem_product, mem_range, mem_Icc, and_assoc]
  rfl

theorem cells_card_lower (σ : Signs) (hk : 0 < k) (hkm : k ≤ m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) (hcut : 100 ≤ (k : ℝ) * δ * width j)
    (hl : l < 16^j) :
    (k : ℝ) * m * δ * (width j)^2 / 30 ≤ ((cells σ k m δ j l).card : ℝ) := by
  refine (rectangle_size hkm hd hs hcut).trans (Nat.cast_le.mpr ?_)
  have hsub : univ.map (rectangle σ k m δ j l) ⊆ cells σ k m δ j l := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := mem_map.mp ht
    exact mem_cells.mpr (rectangle_mem σ hk hkm hd hs hcut hl v)
  simpa only [card_map, card_univ, Fintype.card_prod, Fintype.card_fin] using card_le_card hsub

theorem cells_disjoint {j' l' : ℕ} (σ : Signs) (k : ℕ) (hm : 0 < m) (hd : 0 < δ)
    (hne : (j, l) ≠ (j', l')) :
    Disjoint (cells σ k m δ j l) (cells σ k m δ j' l') := by
  apply disjoint_left.mpr
  intro t ha hb
  have he := (mem_cells.mp ha).2.2.2.unique (mem_cells.mp hb).2.2.2 (by positivity) hd
  exact hne (Prod.ext he.1 he.2)

end KiwiLean.P5a.Query
