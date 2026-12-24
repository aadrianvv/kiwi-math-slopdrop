import KiwiLean.R400.RadialStarTrimmed
import KiwiLean.R400.RadialStarDomain

/-! # The five actual closed rectangles in one trimmed angular gap

The central three rectangles meet the cutoff where the polynomial bump
vanishes. Both angular margins stay in the safe upper strip. The only
rectangle below the collar stays strictly inside a gap between forbidden
rays. This file fixes all contact sets, and supplies the literal piecewise
polynomial trial with matching traces. -/

set_option autoImplicit false

open Set
open scoped Topology

namespace KiwiLean.R400.RadialStarTiles

open RadialStarEnergy
open RadialStarDomain

noncomputable section

structure Gap where
  low : ℝ
  high : ℝ
  good : low < high

def Gap.width (g : Gap) : ℝ := g.high-g.low
def Gap.innerLo (g : Gap) : ℝ := g.low + g.width/200
def Gap.innerHi (g : Gap) : ℝ := g.high - g.width/200
def Gap.coreWidth (g : Gap) : ℝ := trimmedFraction*g.width
def Gap.half (g : Gap) : ℝ := g.coreWidth/2
def Gap.mid (g : Gap) : ℝ := radialMargin+g.half
def outer : ℝ := radialMargin+effectiveWidth

theorem Gap.width_pos (g : Gap) : 0 < g.width := sub_pos.mpr g.good
theorem Gap.core_pos (g : Gap) : 0 < g.coreWidth := by
  unfold Gap.coreWidth trimmedFraction
  exact mul_pos (by norm_num) g.width_pos

theorem Gap.trim_gap (g : Gap) : g.innerHi-g.innerLo = g.coreWidth := by
  unfold Gap.innerHi Gap.innerLo Gap.coreWidth Gap.width trimmedFraction
  ring

theorem Gap.low_lt_innerLo (g : Gap) : g.low < g.innerLo := by
  unfold Gap.innerLo
  linarith [g.width_pos]

theorem Gap.innerHi_lt_high (g : Gap) : g.innerHi < g.high := by
  unfold Gap.innerHi
  linarith [g.width_pos]

theorem Gap.innerLo_lt_innerHi (g : Gap) : g.innerLo < g.innerHi := by
  linarith [g.trim_gap, g.core_pos]

theorem Gap.radialMargin_lt_mid (g : Gap) : radialMargin < g.mid := by
  unfold Gap.mid Gap.half
  linarith [g.core_pos]

theorem Gap.mid_lt_outer (g : Gap) (hw : g.width ≤ 2*Real.pi) : g.mid < outer := by
  unfold Gap.mid Gap.half Gap.coreWidth outer
  linarith [upper_half_cell_fits hw]

inductive Tile
  | left | below | middle | above | right
  deriving DecidableEq

instance : Fintype Tile where
  elems := {Tile.left, Tile.below, Tile.middle, Tile.above, Tile.right}
  complete i := by cases i <;> decide

open Tile

def xLo (g : Gap) : Tile → ℝ
  | below => radialMargin-g.half
  | above => g.mid
  | _ => radialMargin

def xHi (g : Gap) : Tile → ℝ
  | below => radialMargin
  | middle => g.mid
  | _ => outer

def yLo (g : Gap) : Tile → ℝ
  | left => g.low
  | right => g.innerHi
  | _ => g.innerLo

def yHi (g : Gap) : Tile → ℝ
  | left => g.innerLo
  | right => g.high
  | _ => g.innerHi

def tile (g : Gap) (i : Tile) : Set (ℝ × ℝ) :=
  Icc (xLo g i, yLo g i) (xHi g i, yHi g i)

theorem tile_nonempty_bounds (g : Gap) (hw : g.width ≤ 2*Real.pi) (i : Tile) :
    xLo g i ≤ xHi g i ∧ yLo g i ≤ yHi g i := by
  have h := g.mid_lt_outer hw
  have m := g.radialMargin_lt_mid
  have h0 : radialMargin ≤ outer := m.le.trans h.le
  have h1 : radialMargin-g.half ≤ radialMargin := by unfold Gap.half; linarith [g.core_pos]
  cases i with
  | left => exact ⟨h0,g.low_lt_innerLo.le⟩
  | below => exact ⟨h1,g.innerLo_lt_innerHi.le⟩
  | middle => exact ⟨m.le,g.innerLo_lt_innerHi.le⟩
  | above => exact ⟨h.le,g.innerLo_lt_innerHi.le⟩
  | right => exact ⟨h0,g.innerHi_lt_high.le⟩

/-- Every closed tile lies in the actual open slit-domain. -/
theorem tile_in_star (L : ℝ) (marks : Finset ℂ) (g : Gap)
    (top : outer < L) (hw : g.width ≤ 2*Real.pi)
    (noCut : ∀ t ∈ Ioo g.low g.high, t ∉ forbidden marks) (i : Tile) :
    MapsTo (fun p : ℝ×ℝ => point p.1 p.2) (tile g i) (star L marks) := by
  intro p hp
  have rect : (xLo g i ≤ p.1 ∧ yLo g i ≤ p.2) ∧ (p.1 ≤ xHi g i ∧ p.2 ≤ yHi g i) := hp
  have mid_lt := g.mid_lt_outer hw
  have cap : xHi g i ≤ outer := by
    cases i <;> simp only [xHi] <;> linarith [g.radialMargin_lt_mid,mid_lt]
  change (point p.1 p.2).re < L ∧
    (0 < (point p.1 p.2).re ∨ (point p.1 p.2).im ∉ forbidden marks)
  simp only [point_re,point_im]
  refine ⟨lt_of_le_of_lt (rect.2.1.trans cap) top, ?_⟩
  cases i with
  | below =>
    exact Or.inr (noCut _ ⟨g.low_lt_innerLo.trans_le rect.1.2,rect.2.2.trans_lt g.innerHi_lt_high⟩)
  | left => exact Or.inl (radialMargin_pos.trans_le rect.1.1)
  | middle => exact Or.inl (radialMargin_pos.trans_le rect.1.1)
  | above => exact Or.inl ((radialMargin_pos.trans g.radialMargin_lt_mid).trans_le rect.1.1)
  | right => exact Or.inl (radialMargin_pos.trans_le rect.1.1)

def base (p : ℝ×ℝ) : ℝ := (p.1-radialMargin)/effectiveWidth

def trial (g : Gap) (i : Tile) (p : ℝ×ℝ) : ℝ :=
  match i with
  | below => cell effectiveWidth g.coreWidth 0 (-1) (p.1-radialMargin) (p.2-g.innerLo)
  | middle => cell effectiveWidth g.coreWidth 1 1 (p.1-radialMargin) (p.2-g.innerLo)
  | _ => base p

theorem trial_contDiff (g : Gap) (i : Tile) : ContDiff ℝ 1 (trial g i) := by
  have B : ContDiff ℝ 1 base := by unfold base; fun_prop
  cases i with
  | left => exact B
  | above => exact B
  | right => exact B
  | below =>
    change ContDiff ℝ 1 (fun p : ℝ×ℝ =>
      cell effectiveWidth g.coreWidth 0 (-1) (p.1-radialMargin) (p.2-g.innerLo))
    unfold cell h ramp
    fun_prop
  | middle =>
    change ContDiff ℝ 1 (fun p : ℝ×ℝ =>
      cell effectiveWidth g.coreWidth 1 1 (p.1-radialMargin) (p.2-g.innerLo))
    unfold cell h ramp
    fun_prop

structure Matches (g : Gap) (v : Tile → (ℝ×ℝ) → ℝ) : Prop where
  leftTop : ∀ y ∈ Icc g.low g.innerLo, v left (outer,y) = 1
  rightTop : ∀ y ∈ Icc g.innerHi g.high, v right (outer,y) = 1
  aboveTop : ∀ y ∈ Icc g.innerLo g.innerHi, v above (outer,y) = 1
  leftBottom : ∀ y ∈ Icc g.low g.innerLo, v left (radialMargin,y) = 0
  rightBottom : ∀ y ∈ Icc g.innerHi g.high, v right (radialMargin,y) = 0
  coreBottom : ∀ y ∈ Icc g.innerLo g.innerHi, v below (radialMargin-g.half,y) = 0
  coreLeft : ∀ x ∈ Icc (radialMargin-g.half) radialMargin, v below (x,g.innerLo) = 0
  coreRight : ∀ x ∈ Icc (radialMargin-g.half) radialMargin, v below (x,g.innerHi) = 0
  lowerSeam : ∀ y ∈ Icc g.innerLo g.innerHi, v below (radialMargin,y) = v middle (radialMargin,y)
  upperSeam : ∀ y ∈ Icc g.innerLo g.innerHi, v middle (g.mid,y) = v above (g.mid,y)
  midLeft : ∀ x ∈ Icc radialMargin g.mid, v left (x,g.innerLo) = v middle (x,g.innerLo)
  upperLeft : ∀ x ∈ Icc g.mid outer, v left (x,g.innerLo) = v above (x,g.innerLo)
  midRight : ∀ x ∈ Icc radialMargin g.mid, v middle (x,g.innerHi) = v right (x,g.innerHi)
  upperRight : ∀ x ∈ Icc g.mid outer, v above (x,g.innerHi) = v right (x,g.innerHi)

theorem trial_matches (g : Gap) : Matches g (trial g) := by
  have w : g.coreWidth ≠ 0 := g.core_pos.ne'
  have pl : effectiveWidth ≠ 0 := by norm_num [effectiveWidth]
  have baseTop (y : ℝ) : base (outer,y) = 1 := by
    change (radialMargin+effectiveWidth-radialMargin)/effectiveWidth = 1
    rw [add_sub_cancel_left, div_self pl]
  have baseBottom (y : ℝ) : base (radialMargin,y) = 0 := by simp [base]
  have zeroAngle : h g.coreWidth 0 = 0 := by simp [h]
  have fullAngle : h g.coreWidth g.coreWidth = 0 := by simp [h]
  have lowRamp : ramp g.coreWidth (-1) (-g.half) = 0 := by
    unfold ramp Gap.half
    field_simp
    ring
  have highRamp : ramp g.coreWidth 1 g.half = 0 := by
    unfold ramp Gap.half
    field_simp
    norm_num
  constructor
  · intro y _; exact baseTop y
  · intro y _; exact baseTop y
  · intro y _; exact baseTop y
  · intro y _; exact baseBottom y
  · intro y _; exact baseBottom y
  · intro y _
    have e : radialMargin-g.half-radialMargin = -g.half := by ring
    simp only [trial, e, cell, lowRamp, zero_mul, zero_div, mul_zero, add_zero]
  · intro x _
    simp [trial, cell, zeroAngle]
  · intro x _
    simp [trial, cell, g.trim_gap, fullAngle]
  · intro y _
    simp [trial, cell, ramp]
  · intro y _
    change cell effectiveWidth g.coreWidth 1 1 (g.mid-radialMargin) (y-g.innerLo) =
      (g.mid-radialMargin)/effectiveWidth
    rw [show g.mid-radialMargin = g.half by unfold Gap.mid; ring]
    simp [cell, highRamp]
  · intro x _
    simp [trial, base, cell, zeroAngle]
  · intro _ _; rfl
  · intro x _
    simp [trial, base, cell, g.trim_gap, fullAngle]
  · intro _ _; rfl

end

end KiwiLean.R400.RadialStarTiles
