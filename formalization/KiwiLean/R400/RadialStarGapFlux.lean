import KiwiLean.R400.RadialStarTiles
import KiwiLean.R400.RadialStarFlux

/-!
# Summing the five Green identities inside one trimmed angular gap

Every internal face cancels using the equal traces proved in
RadialStarTiles. The bottom and the two sides of the trimmed downward
finger are forced to zero. Only the full top face and the two outer
angular faces of the gap survive. The latter cancel cyclically in the
subsequent assembly.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Interval Topology

namespace KiwiLean.R400.RadialStarTiles

open RadialStarDomain
open RadialStarFlux RadialStarEnergy
open Tile

noncomputable section

def xFace (φ : ℂ → ℂ) (v : (ℝ×ℝ) → ℝ) (x a b : ℝ) : ℝ :=
  ∫ y in a..b, v (x,y) * gx φ (x,y)

def yFace (φ : ℂ → ℂ) (v : (ℝ×ℝ) → ℝ) (y a b : ℝ) : ℝ :=
  ∫ x in a..b, v (x,y) * gy φ (x,y)

def gapPair (φ : ℂ → ℂ) (g : Gap) (v : Tile → (ℝ×ℝ) → ℝ) : ℝ :=
  ∑ i : Tile, ∫ p in tile g i, paired φ (v i) p

private theorem xFace_eq {a b : ℝ} (le : a ≤ b) (φ : ℂ → ℂ)
    {v w : (ℝ×ℝ) → ℝ} (x : ℝ) (eq : ∀ y ∈ Icc a b, v (x,y) = w (x,y)) :
    xFace φ v x a b = xFace φ w x a b := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le le] at hy
  change v (x,y) * gx φ (x,y) = w (x,y) * gx φ (x,y)
  rw [eq y hy]

private theorem yFace_eq {a b : ℝ} (le : a ≤ b) (φ : ℂ → ℂ)
    {v w : (ℝ×ℝ) → ℝ} (y : ℝ) (eq : ∀ x ∈ Icc a b, v (x,y) = w (x,y)) :
    yFace φ v y a b = yFace φ w y a b := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le le] at hx
  change v (x,y) * gy φ (x,y) = w (x,y) * gy φ (x,y)
  rw [eq x hx]

private theorem xFace_zero {a b : ℝ} (le : a ≤ b) (φ : ℂ → ℂ)
    {v : (ℝ×ℝ) → ℝ} (x : ℝ) (eq : ∀ y ∈ Icc a b, v (x,y) = 0) :
    xFace φ v x a b = 0 := by
  rw [xFace_eq le φ x (w := fun _ => 0) eq]
  simp [xFace]

private theorem yFace_zero {a b : ℝ} (le : a ≤ b) (φ : ℂ → ℂ)
    {v : (ℝ×ℝ) → ℝ} (y : ℝ) (eq : ∀ x ∈ Icc a b, v (x,y) = 0) :
    yFace φ v y a b = 0 := by
  rw [yFace_eq le φ y (w := fun _ => 0) eq]
  simp [yFace]

private theorem xFace_one {a b : ℝ} (le : a ≤ b) (φ : ℂ → ℂ)
    {v : (ℝ×ℝ) → ℝ} (x : ℝ) (eq : ∀ y ∈ Icc a b, v (x,y) = 1) :
    xFace φ v x a b = ∫ y in a..b, gx φ (x,y) := by
  rw [xFace_eq le φ x (w := fun _ => 1) eq]
  simp [xFace]

private theorem j_top_mem {L x : ℝ} {marks : Finset ℂ} (left : 0 < x) (right : x < L)
    (y : ℝ) : j (x,y) ∈ star L marks := by
  rw [j_apply]
  change (point x y).re < L ∧ (0 < (point x y).re ∨ (point x y).im ∉ forbidden marks)
  simp only [point_re,point_im]
  exact ⟨right, Or.inl left⟩

private theorem j_upper_mem {L : ℝ} {marks : Finset ℂ} (top : outer < L) {x : ℝ}
    (hx : x ∈ Icc radialMargin outer) (y : ℝ) : j (x,y) ∈ star L marks :=
  j_top_mem (radialMargin_pos.trans_le hx.1) (hx.2.trans_lt top) y

private theorem upper_side_cont {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (top : outer < L)
    (v : (ℝ×ℝ) → ℝ) (hV : ContDiffOn ℝ 1 v (j ⁻¹' star L marks)) (y : ℝ) :
    ContinuousOn (fun x => v (x,y) * gy φ (x,y)) (Icc radialMargin outer) := by
  apply ContinuousOn.mul
  · exact hV.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => j_upper_mem top hx y)
  · have cg : ContinuousOn (gy φ) (j ⁻¹' star L marks) := fun p hp =>
      (gy_hasFDerivAt (an _ hp)).continuousAt.continuousWithinAt
    exact cg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => j_upper_mem top hx y)

private theorem outerGySplit {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (top : outer < L)
    (v : (ℝ×ℝ) → ℝ) (hV : ContDiffOn ℝ 1 v (j ⁻¹' star L marks))
    (y m : ℝ) (hm : m ∈ Icc radialMargin outer) :
    yFace φ v y radialMargin outer = yFace φ v y radialMargin m + yFace φ v y m outer := by
  let b : ℝ → ℝ := fun x => v (x,y) * gy φ (x,y)
  have ci : ContinuousOn b (Icc radialMargin outer) := upper_side_cont an top v hV y
  have left : IntervalIntegrable b volume radialMargin m := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm.1]
    exact ci.mono (Icc_subset_Icc le_rfl hm.2)
  have right : IntervalIntegrable b volume m outer := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm.2]
    exact ci.mono (Icc_subset_Icc hm.1 le_rfl)
  exact (intervalIntegral.integral_add_adjacent_intervals left right).symm

theorem gx_on_outer_cont {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (top : outer < L) :
    Continuous (fun y => gx φ (outer,y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have outerPos : 0 < outer := by unfold outer effectiveWidth; linarith [radialMargin_pos]
  have hg := (gx_hasFDerivAt (an _ (j_top_mem outerPos top y))).continuousAt
  exact hg.comp (continuous_const.prodMk continuous_id).continuousAt

private theorem tile_green {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (g : Gap) (hw : g.width ≤ 2*Real.pi)
    (i : Tile) (v : (ℝ×ℝ) → ℝ) (hV : ContDiffOn ℝ 1 v (j ⁻¹' star L marks))
    (tileIn : MapsTo j (tile g i) (star L marks)) :
    (∫ p in tile g i, paired φ v p) =
      (yFace φ v (yHi g i) (xLo g i) (xHi g i) -
        yFace φ v (yLo g i) (xLo g i) (xHi g i)) +
      xFace φ v (xHi g i) (yLo g i) (yHi g i) -
        xFace φ v (xLo g i) (yLo g i) (yHi g i) := by
  let a := xLo g i; let b := xHi g i; let c := yLo g i; let d := yHi g i
  obtain ⟨hab,hcd⟩ := tile_nonempty_bounds g hw i
  have box_eq : tile g i = Icc a b ×ˢ Icc c d := (Icc_prod_Icc a b c d).symm
  have op : IsOpen (j ⁻¹' star L marks) := (star_open L marks).preimage j.continuous
  have whole : MapsTo j ([[a,b]] ×ˢ [[c,d]]) (star L marks) := by
    rwa [uIcc_of_le hab, uIcc_of_le hcd, ← box_eq]
  have geo := rectangle_flux_identity_on an v op hV a b c d whole whole
  have contD : ContinuousOn (fderiv ℝ v) (tile g i) :=
    (hV.continuousOn_fderiv_of_isOpen op (by norm_num)).mono tileIn
  have cvx : ContinuousOn (fun p => (fderiv ℝ v p) (1,0)) (tile g i) :=
    contD.clm_apply continuousOn_const
  have cvy : ContinuousOn (fun p => (fderiv ℝ v p) (0,1)) (tile g i) :=
    contD.clm_apply continuousOn_const
  have cgx : ContinuousOn (gx φ) (tile g i) := fun p hp =>
    (gx_hasFDerivAt (an _ (tileIn hp))).continuousAt.continuousWithinAt
  have cgy : ContinuousOn (gy φ) (tile g i) := fun p hp =>
    (gy_hasFDerivAt (an _ (tileIn hp))).continuousAt.continuousWithinAt
  have ci : IntegrableOn (paired φ v) (tile g i) :=
    ((cgx.mul cvx).add (cgy.mul cvy)).integrableOn_compact
      (by rw [box_eq]; exact isCompact_Icc.prod isCompact_Icc)
  rw [box_eq, Measure.volume_eq_prod] at ci
  have ha : a ≤ b := hab
  have hc : c ≤ d := hcd
  calc
    _ = ∫ x in Icc a b, ∫ y in Icc c d, paired φ v (x,y) := by
      rw [box_eq, Measure.volume_eq_prod]
      exact setIntegral_prod _ ci
    _ = ∫ x in a..b, ∫ y in c..d, paired φ v (x,y) := by
      simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hc,
        setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    _ = _ := geo

/-- The exact flux pairing on all five boxes, with only the top and
two outer-angle faces left over. -/
theorem gap_pair_flux {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (top : outer < L)
    (g : Gap) (hw : g.width ≤ 2*Real.pi)
    (noCut : ∀ y ∈ Ioo g.low g.high, y ∉ forbidden marks)
    (v : Tile → (ℝ×ℝ) → ℝ)
    (smooth : ∀ i, ContDiffOn ℝ 1 (v i) (j ⁻¹' star L marks))
    (mt : Matches g v) :
    gapPair φ g v =
      (∫ y in g.low..g.high, gx φ (outer,y)) +
      yFace φ (v right) g.high radialMargin outer -
      yFace φ (v left) g.low radialMargin outer := by
  have tileIn (i : Tile) : MapsTo j (tile g i) (star L marks) := by
    intro p hp; rw [j_apply]; exact tile_in_star L marks g top hw noCut i hp
  have eq (i : Tile) := tile_green an g hw i (v i) (smooth i) (tileIn i)
  have eqL := eq left; have eqR := eq right
  have eqB := eq below; have eqM := eq middle; have eqA := eq above
  simp only [xLo,xHi,yLo,yHi] at eqL eqR eqB eqM eqA
  have angleL := g.low_lt_innerLo.le
  have angleR := g.innerHi_lt_high.le
  have angleM := g.innerLo_lt_innerHi.le
  have mL := g.radialMargin_lt_mid.le
  have mR := (g.mid_lt_outer hw).le
  have bL : radialMargin-g.half ≤ radialMargin := by unfold Gap.half; linarith [g.core_pos]
  have hLbottom := xFace_zero angleL φ radialMargin mt.leftBottom
  have hRbottom := xFace_zero angleR φ radialMargin mt.rightBottom
  have hBbottom := xFace_zero angleM φ (radialMargin-g.half) mt.coreBottom
  have hBleft := yFace_zero bL φ g.innerLo mt.coreLeft
  have hBright := yFace_zero bL φ g.innerHi mt.coreRight
  have hLtop := xFace_one angleL φ outer mt.leftTop
  have hRtop := xFace_one angleR φ outer mt.rightTop
  have hAtop := xFace_one angleM φ outer mt.aboveTop
  have axialLower := xFace_eq angleM φ radialMargin mt.lowerSeam
  have axialUpper := xFace_eq angleM φ g.mid mt.upperSeam
  have seamLM := yFace_eq mL φ g.innerLo mt.midLeft
  have seamLA := yFace_eq mR φ g.innerLo mt.upperLeft
  have seamMR := yFace_eq mL φ g.innerHi mt.midRight
  have seamAR := yFace_eq mR φ g.innerHi mt.upperRight
  have splitL := outerGySplit an top (v left) (smooth left) g.innerLo g.mid ⟨mL,mR⟩
  have splitR := outerGySplit an top (v right) (smooth right) g.innerHi g.mid ⟨mL,mR⟩
  have c := gx_on_outer_cont an top
  have hTop1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable g.low g.innerLo) (c.intervalIntegrable g.innerLo g.innerHi)
  have hTop2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable g.low g.innerHi) (c.intervalIntegrable g.innerHi g.high)
  have htop : (∫ y in g.low..g.innerLo, gx φ (outer,y)) +
      (∫ y in g.innerLo..g.innerHi, gx φ (outer,y)) +
      (∫ y in g.innerHi..g.high, gx φ (outer,y)) =
      (∫ y in g.low..g.high, gx φ (outer,y)) := by rw [hTop1, hTop2]
  have univ : (Finset.univ : Finset Tile) = {left,below,middle,above,right} := rfl
  unfold gapPair
  have nL : left ∉ ({below,middle,above,right} : Finset Tile) := by decide
  have nB : below ∉ ({middle,above,right} : Finset Tile) := by decide
  have nM : middle ∉ ({above,right} : Finset Tile) := by decide
  have nA : above ∉ ({right} : Finset Tile) := by decide
  rw [univ, Finset.sum_insert nL, Finset.sum_insert nB, Finset.sum_insert nM,
    Finset.sum_insert nA, Finset.sum_singleton]
  linear_combination eqL + eqB + eqM + eqA + eqR + splitL - splitR -
    hLbottom - hRbottom - hBbottom - hBleft + hBright + hLtop + hRtop + hAtop +
    axialLower + axialUpper + seamLM + seamLA + seamMR + seamAR + htop

end

end KiwiLean.R400.RadialStarTiles
