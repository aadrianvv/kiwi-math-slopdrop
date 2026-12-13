module

public import KiwiLean.P5a.QueryProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query bands and allocation

The coordinate `x` is a row endpoint and `y` a tree rank counted from the
end. Bands for an arbitrary transcript are pairwise disjoint. For a successful
row all queried ranks avoid the allocated interval even after rounding.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

/-- The query made just before the sign choice in cell `i` of scale `j`. -/
def band (σ : Signs) (m δ : ℝ) (j i : ℕ) (x y : ℝ) : Prop :=
  i < 16^j ∧ middle j i x ∧ |y - m * profile σ δ j x| ≤ m * δ * width j / 10

variable {σ τ : Signs} {j i h l : ℕ} {x y m δ : ℝ}

/-- The current query is determined before its sign is chosen. -/
theorem band_congr (he : ∀ r < j, ∀ c, σ r c = τ r c) :
    band σ m δ j i x y ↔ band τ m δ j i x y := by
  unfold band
  rw [profile_congr (σ := σ) (τ := τ) (x := x) (fun r hr => he r hr _)]

theorem band.rank_bounds (hb : band σ m δ j i x y) (hm : 0 < m) (hd : 0 < δ)
    (hs : 2 * δ * (j + 1 : ℕ) ≤ 1 / 2) : 0 < y ∧ y ≤ 2 * m := by
  obtain ⟨hi, hx, hy⟩ := hb
  have hu := hx.upper hi
  have hw := width_pos j
  have hw' : width j ≤ 1 := by
    unfold width
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [Nat.cast_succ] at hs
  have hs' : 2 * δ * j ≤ 1 / 2 := by linarith
  have hδ : δ ≤ 1 / 4 := by linarith [mul_nonneg hd.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨h₁, h₂⟩ := profile_bounds σ hd.le hs' hx.nonneg (by linarith)
  have hlo : width j / 8 ≤ profile σ δ j x := by linarith
  have hhi : profile σ δ j x ≤ 3 / 2 := by linarith [hx.nonneg]
  have her := mul_le_mul_of_nonneg_left hδ (mul_pos hm hw).le
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  constructor
  · linarith only [hy₁, her, mul_le_mul_of_nonneg_left hlo hm.le, mul_pos hm hw]
  · linarith only [hy₂, her, mul_le_mul_of_nonneg_left hhi hm.le,
      mul_le_mul_of_nonneg_left hw' hm.le, hm]

/-- The pre-query band has radius `mδu/10`, so every rank in it has a
margin of at least `mδu/3` from all later profile centers. -/
theorem band.margin (hb : band σ m δ j i x y) (hm : 0 < m) (hd : 0 < δ) (hj : j < h) :
    let gap := m * δ * width j / 3
    if σ j i then y + gap ≤ m * profile σ δ h x
    else m * profile σ δ h x + gap ≤ y := by
  have hs := hb.2.1.separation σ hd.le hj
  have hy := abs_le.mp hb.2.2
  dsimp only at hs ⊢
  split <;> rename_i he <;> simp [he] at hs <;>
    linarith only [hy, mul_le_mul_of_nonneg_left hs hm.le]

theorem band.excludes_later (hb : band σ m δ j i x y) (hm : 0 < m) (hd : 0 < δ)
    (hj : j < h) : ¬ band σ m δ h l x y := by
  intro hb'
  have hrad := mul_le_mul_of_nonneg_left (width_later hj) (mul_pos hm hd).le
  have hgap := hb.margin hm hd hj
  have hy := abs_le.mp hb'.2.2
  have hpos := mul_pos (mul_pos hm hd) (width_pos j)
  dsimp only at hgap
  split at hgap <;> linarith only [hgap, hrad, hpos, hy]

/-- A rank at a given row is queried at most once, across all grid cells
and all scales of the transcript. -/
theorem band.unique (hb : band σ m δ j i x y) (hb' : band σ m δ h l x y)
    (hm : 0 < m) (hd : 0 < δ) : j = h ∧ i = l := by
  rcases lt_trichotomy j h with hj | rfl | hj
  · exact (hb.excludes_later hm hd hj hb').elim
  · exact ⟨rfl, hb.2.1.cell_eq.symm.trans hb'.2.1.cell_eq⟩
  · exact (hb'.excludes_later hm hd hj hb).elim

/-- At the row from `p` to `x`, reserve a suffix of this fraction of the
active roots. -/
noncomputable def ratio (σ : Signs) (δ : ℝ) (h : ℕ) (p x : ℝ) : ℝ :=
  profile σ δ h x / profile σ δ h p

noncomputable def reserved (σ : Signs) (δ : ℝ) (h : ℕ) (p x : ℝ) (N : ℕ) : ℕ :=
  ⌊ratio σ δ h p x * N⌋₊

variable {p : ℝ} {N z : ℕ}

theorem ratio_bounds (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hx : x ≤ 1) :
    0 ≤ ratio σ δ h p x ∧ ratio σ δ h p x ≤ 1 ∧
      ratio σ δ h p x * profile σ δ h p = profile σ δ h x := by
  have hpre := (profile_bounds σ hd hs hp (hpx.le.trans hx)).1
  have hpre' : 0 < profile σ δ h p := by linarith
  have hpost := (profile_bounds σ hd hs (hp.trans hpx.le) hx).1
  have hstep := (profile_step σ hd hs hp hpx.le).1
  unfold ratio
  exact ⟨div_nonneg (by linarith) hpre'.le, (div_le_one hpre').mpr (by linarith),
    div_mul_cancel₀ _ hpre'.ne'⟩

/-- The real-valued reservation target inherits the same absolute error as the
active count, since `0 ≤ q ≤ 1`. -/
theorem target_error (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hx : x ≤ 1)
    (hgood : |(N : ℝ) - m * profile σ δ h p| ≤ m * (x - p) / 100) :
    |ratio σ δ h p x * N - m * profile σ δ h x| ≤ m * (x - p) / 100 := by
  obtain ⟨hq, hq', he⟩ := ratio_bounds σ hd hs hp hpx hx
  rw [← he, mul_left_comm m, ← mul_sub, abs_mul, abs_of_nonneg hq]
  exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans hgood

theorem reserved_le (σ : Signs) (N : ℕ) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hx : x ≤ 1) :
    reserved σ δ h p x N ≤ N := by
  obtain ⟨_, hq, _⟩ := ratio_bounds σ hd hs hp hpx hx
  unfold reserved
  exact (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg N) hq)).trans_eq
    (Nat.floor_natCast N)

/-- The cutoff `δu ≥ 100/k` dominates both the row-to-row profile change and
the allowed count error. Applying the floor costs nothing for integral ranks. -/
theorem band.reservation (hb : band σ m δ j i x z) (hm : 0 < m) (hd : 0 < δ)
    (hj : j < h) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hcut : 100 * (x - p) ≤ δ * width j)
    (hgood : |(N : ℝ) - m * profile σ δ h p| ≤ m * (x - p) / 100) :
    if σ j i then z ≤ reserved σ δ h p x N else N < z := by
  have hx : x ≤ 1 := by linarith [hb.2.1.upper hb.1, width_pos j]
  have hgap := hb.margin hm hd hj
  have hcut' := mul_le_mul_of_nonneg_left hcut hm.le
  have hpos := mul_pos hm (sub_pos.mpr hpx)
  dsimp only at hgap
  split <;> rename_i he <;> simp [he] at hgap
  · apply Nat.le_floor
    have htar := abs_le.mp (target_error σ hd.le hs hp hpx hx hgood)
    linarith only [hgap, hcut', hpos, htar]
  · have hstep := mul_le_mul_of_nonneg_left (profile_step σ hd.le hs hp hpx.le).2 hm.le
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith only [hgap, hcut', hpos, hstep, abs_le.mp hgood]

/-- No queried rank belongs to the allocated interval. -/
theorem band.not_allocated (hb : band σ m δ j i x z) (hm : 0 < m) (hd : 0 < δ)
    (hj : j < h) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hcut : 100 * (x - p) ≤ δ * width j)
    (hgood : |(N : ℝ) - m * profile σ δ h p| ≤ m * (x - p) / 100) :
    ¬ (reserved σ δ h p x N < z ∧ z ≤ N) := by
  have hr := hb.reservation hm hd hj hs hp hpx hcut hgood
  rintro ⟨hl, hu⟩
  split at hr
  · exact (not_lt.mpr hr) hl
  · exact (not_lt.mpr hu) hr

/-- The deterministic row conclusion with the actual grid coordinates and
success threshold of the multiscale construction. Row `r` starts at `r/k`. -/
theorem band.grid_reservation {k r : ℕ} (hr : r < k)
    (hb : band σ m δ j i (↑(r+1 : ℕ) / (k : ℝ)) z) (hm : 0 < m) (hd : 0 < δ)
    (hj : j < h) (hs : 2 * δ * h ≤ 1 / 2) (hcut : 100 / k ≤ δ * width j)
    (hgood : |(N : ℝ) - m * profile σ δ h (r / (k : ℝ))| ≤ m / (100 * k)) :
    if σ j i then z ≤ reserved σ δ h (r / (k : ℝ)) (↑(r+1 : ℕ) / (k : ℝ)) N
    else N < z := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hr
  have hx : ↑(r+1 : ℕ) / (k : ℝ) - r / (k : ℝ) = 1 / k := by
    rw [Nat.cast_succ, add_div, add_sub_cancel_left]
  apply hb.reservation hm hd hj hs (by positivity) (sub_pos.mp (hx.symm ▸ one_div_pos.mpr hk))
  · rw [hx, ← mul_div_assoc, mul_one]
    exact hcut
  · rw [hx, ← mul_div_assoc, mul_one, div_div, mul_comm (k : ℝ)]
    exact hgood

/-- Before division by the child width, the error in an allocation is
`(1-q)` times the count error, plus the fractional part of the reservation. -/
theorem allocated_error (σ : Signs) (m : ℝ) (N : ℕ) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hp : 0 ≤ p) (hpx : p < x) (hx : x ≤ 1) :
    let q := ratio σ δ h p x
    let err := (N : ℝ) - m * profile σ δ h p
    let ideal := m * (profile σ δ h p - profile σ δ h x)
    |((N - reserved σ δ h p x N : ℕ) : ℝ) - ideal| ≤ (1 - q) * |err| + 1 := by
  dsimp only
  obtain ⟨hq, hq', he⟩ := ratio_bounds σ hd hs hp hpx hx
  let q := ratio σ δ h p x
  have hid : (N : ℝ) - reserved σ δ h p x N - m * (profile σ δ h p - profile σ δ h x) =
      (1 - q) * (N - m * profile σ δ h p) + (q * N - reserved σ δ h p x N) := by
    unfold q
    rw [← he]
    ring
  rw [Nat.cast_sub (reserved_le σ N hd hs hp hpx hx), hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq')]
  · have h₁ := Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg N))
    have h₂ := Nat.lt_floor_add_one (q * N)
    unfold reserved
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith

/-- On success, if the profile slope deviates from `-1` by at most `1/4`
and the nominal allocation is at least five, then each child gets between
half and twice its nominal number of roots. -/
theorem allocated_support (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 4)
    (hp : 0 ≤ p) (hpx : p < x) (hx : x ≤ 1) (hm : 0 < m) (hlarge : 5 ≤ m * (x - p))
    (hgood : |(N : ℝ) - m * profile σ δ h p| ≤ m * (x - p) / 100) :
    m * (x - p) / 2 ≤ ((N - reserved σ δ h p x N : ℕ) : ℝ) ∧
    ((N - reserved σ δ h p x N : ℕ) : ℝ) ≤ 2 * m * (x - p) := by
  have hs' : 2 * δ * h ≤ 1 / 2 := by linarith
  obtain ⟨hq, _, _⟩ := ratio_bounds σ hd hs' hp hpx hx
  have h₁ := allocated_error σ m N hd hs' hp hpx hx
  dsimp only at h₁
  have h₂ := mul_le_of_le_one_left (abs_nonneg ((N : ℝ) - m * profile σ δ h p))
    (sub_le_self 1 hq)
  have h₃ := abs_le.mp (h₁.trans (add_le_add (h₂.trans hgood) le_rfl))
  have h₄ := (profile_slope σ h hd hp hpx.le).trans
    (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hpx.le))
  obtain ⟨hl, hu⟩ := abs_le.mp h₄
  constructor <;> linarith only [h₃, hlarge, mul_le_mul_of_nonneg_left hl hm.le,
    mul_le_mul_of_nonneg_left hu hm.le]

end KiwiLean.P5a.Query
