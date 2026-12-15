import KiwiLean.R400.RadialStarTiles
import KiwiLean.R400.RadialStarEnergyVariation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exact energy of the five actual polynomial tile branches

Transfer their actual real Fréchet derivative to the two coordinate partials.
Use product-Lebesgue Fubini and the real translations to transplant the
already proved cell integral onto the trimmed-box geometry. The two angular
margins contribute exactly their linear radial energy.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Interval Topology

namespace KiwiLean.R400.RadialStarTiles

open RadialStarEnergy RadialStarEnergyVariation
open Tile

noncomputable section

private theorem dx_eq_of_slice {v : R2 → ℝ} {p : R2} {r : ℝ}
    (hv : DifferentiableAt ℝ v p) (hs : HasDerivAt (fun x : ℝ => v (x,p.2)) r p.1) :
    dx v p = r := by
  have chart : HasDerivAt (fun x : ℝ => (x,p.2)) ((1,0):R2) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hv.hasFDerivAt.comp_hasDerivAt p.1 chart).unique hs

private theorem dy_eq_of_slice {v : R2 → ℝ} {p : R2} {r : ℝ}
    (hv : DifferentiableAt ℝ v p) (hs : HasDerivAt (fun y : ℝ => v (p.1,y)) r p.2) :
    dy v p = r := by
  have chart : HasDerivAt (fun y : ℝ => (p.1,y)) ((0,1):R2) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hv.hasFDerivAt.comp_hasDerivAt p.2 chart).unique hs

private def branch (g : Gap) (a σ : ℝ) (p : R2) : ℝ :=
  cell effectiveWidth g.coreWidth a σ (p.1-radialMargin) (p.2-g.innerLo)

private theorem branchEnergy_eq (g : Gap) (a σ : ℝ) (p : R2) :
    gradientEnergy (branch g a σ) p =
      hEnergy effectiveWidth g.coreWidth a σ (p.1-radialMargin) (p.2-g.innerLo) := by
  have hV : DifferentiableAt ℝ (branch g a σ) p := by
    unfold branch cell h ramp
    fun_prop
  have hx := (cell_hasDerivAt_x effectiveWidth g.coreWidth a σ
      (p.1-radialMargin) (p.2-g.innerLo)).comp p.1
        ((hasDerivAt_id p.1).sub_const radialMargin)
  have hy := (cell_hasDerivAt_t effectiveWidth g.coreWidth a σ
      (p.1-radialMargin) (p.2-g.innerLo)).comp p.2
        ((hasDerivAt_id p.2).sub_const g.innerLo)
  have ex : dx (branch g a σ) p =
      axial effectiveWidth g.coreWidth a σ (p.2-g.innerLo) :=
    dx_eq_of_slice hV (by simpa only [branch,Function.comp_def,id_eq,mul_one] using hx)
  have ey : dy (branch g a σ) p =
      transverse effectiveWidth g.coreWidth σ (p.1-radialMargin) (p.2-g.innerLo) :=
    dy_eq_of_slice hV (by simpa only [branch,Function.comp_def,id_eq,mul_one] using hy)
  rw [gradientEnergy,hEnergy,ex,ey]

private theorem baseEnergy_eq (p : R2) :
    gradientEnergy base p = 1/effectiveWidth^2 := by
  have hV : DifferentiableAt ℝ base p := by unfold base; fun_prop
  have ex : dx base p = 1/effectiveWidth :=
    dx_eq_of_slice hV (((hasDerivAt_id p.1).sub_const radialMargin).div_const effectiveWidth)
  have ey : dy base p = 0 := dy_eq_of_slice hV (hasDerivAt_const p.2 (base p))
  rw [gradientEnergy,ex,ey]
  ring

private theorem tile_energy_iterate (g : Gap) (hw : g.width ≤ 2*Real.pi) (i : Tile) :
    energy (tile g i) (trial g i) =
      ∫ y in yLo g i..yHi g i, ∫ x in xLo g i..xHi g i, gradientEnergy (trial g i) (x,y) := by
  let a := xLo g i; let b := xHi g i; let c := yLo g i; let d := yHi g i
  have hab : a ≤ b := (tile_nonempty_bounds g hw i).1
  have hcd : c ≤ d := (tile_nonempty_bounds g hw i).2
  have box_eq : tile g i = Icc a b ×ˢ Icc c d := (Icc_prod_Icc a b c d).symm
  have C := (trial_contDiff g i).continuous_fderiv (by norm_num)
  have ce : Continuous (gradientEnergy (trial g i)) :=
    (((C.clm_apply continuous_const).pow 2).add ((C.clm_apply continuous_const).pow 2))
  have integrable : IntegrableOn
      (fun p : R2 => gradientEnergy (trial g i) p.swap) (Icc c d ×ˢ Icc a b) :=
    (ce.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at integrable
  unfold energy
  rw [box_eq,Measure.volume_eq_prod,← setIntegral_prod_swap]
  rw [setIntegral_prod _ integrable]
  change (∫ y in Icc c d, ∫ x in Icc a b, gradientEnergy (trial g i) (x,y)) =
    ∫ y in c..d, ∫ x in a..b, gradientEnergy (trial g i) (x,y)
  simp only [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hcd, setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

private theorem below_energy (g : Gap) (hw : g.width ≤ 2*Real.pi) :
    energy (tile g below) (trial g below) =
      ∫ t in 0..g.coreWidth, ∫ x in -g.half..0, hEnergy effectiveWidth g.coreWidth 0 (-1) x t := by
  rw [tile_energy_iterate g hw below]
  change (∫ y in g.innerLo..g.innerHi, ∫ x in radialMargin-g.half..radialMargin,
      gradientEnergy (branch g 0 (-1)) (x,y)) = _
  simp_rw [branchEnergy_eq]
  have e (t : ℝ) :
      (∫ x in radialMargin-g.half..radialMargin,
        hEnergy effectiveWidth g.coreWidth 0 (-1) (x-radialMargin) (t-g.innerLo)) =
      ∫ x in -g.half..0, hEnergy effectiveWidth g.coreWidth 0 (-1) x (t-g.innerLo) := by
    rw [intervalIntegral.integral_comp_sub_right
      (fun x => hEnergy effectiveWidth g.coreWidth 0 (-1) x (t-g.innerLo)) radialMargin,
      show radialMargin-g.half-radialMargin = -g.half by ring, sub_self]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right
    (fun t => ∫ x in -g.half..0, hEnergy effectiveWidth g.coreWidth 0 (-1) x t) g.innerLo,
      sub_self, g.trim_gap]

private theorem middle_energy (g : Gap) (hw : g.width ≤ 2*Real.pi) :
    energy (tile g middle) (trial g middle) =
      ∫ t in 0..g.coreWidth, ∫ x in 0..g.half, hEnergy effectiveWidth g.coreWidth 1 1 x t := by
  rw [tile_energy_iterate g hw middle]
  change (∫ y in g.innerLo..g.innerHi, ∫ x in radialMargin..g.mid,
      gradientEnergy (branch g 1 1) (x,y)) = _
  simp_rw [branchEnergy_eq]
  have e (t : ℝ) :
      (∫ x in radialMargin..g.mid,
        hEnergy effectiveWidth g.coreWidth 1 1 (x-radialMargin) (t-g.innerLo)) =
      ∫ x in 0..g.half, hEnergy effectiveWidth g.coreWidth 1 1 x (t-g.innerLo) := by
    rw [intervalIntegral.integral_comp_sub_right
      (fun x => hEnergy effectiveWidth g.coreWidth 1 1 x (t-g.innerLo)) radialMargin, sub_self,
      show g.mid-radialMargin = g.half by unfold Gap.mid; ring]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right
    (fun t => ∫ x in 0..g.half, hEnergy effectiveWidth g.coreWidth 1 1 x t) g.innerLo,
      sub_self, g.trim_gap]

private theorem base_tile_energy (g : Gap) (hw : g.width ≤ 2*Real.pi) (i : Tile)
    (eq : trial g i = base) :
    energy (tile g i) (trial g i) =
      (yHi g i-yLo g i)*(xHi g i-xLo g i)/effectiveWidth^2 := by
  rw [tile_energy_iterate g hw i, eq]
  simp_rw [baseEnergy_eq, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem axial_inner_cont (L w a σ lo hi : ℝ) :
    Continuous (fun t => ∫ x in lo..hi, hEnergy L w a σ x t) := by
  have identity (t : ℝ) :
      (∫ x in lo..hi, hEnergy L w a σ x t) =
        axial L w a σ t ^ 2 * (hi-lo) +
          (weight L * hPrime w t)^2 * ∫ x in lo..hi, ramp w σ x ^ 2 := by
    have e (x : ℝ) : hEnergy L w a σ x t =
        axial L w a σ t ^ 2 + (weight L * hPrime w t)^2 * ramp w σ x ^ 2 := by
      unfold hEnergy transverse
      ring
    simp_rw [e]
    have cont : Continuous (fun x : ℝ => (weight L * hPrime w t)^2 * ramp w σ x ^ 2) := by
      unfold ramp
      fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const (cont.intervalIntegrable lo hi),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,mul_comm]
  simp_rw [identity]
  unfold axial hPrime h
  fun_prop

theorem trial_energy_eq_trimmed (g : Gap) (hw : g.width ≤ 2*Real.pi) :
    (∑ i : Tile, energy (tile g i) (trial g i)) = trimmedEnergy g.width := by
  have nL : left ∉ ({below,middle,above,right} : Finset Tile) := by decide
  have nB : below ∉ ({middle,above,right} : Finset Tile) := by decide
  have nM : middle ∉ ({above,right} : Finset Tile) := by decide
  have nA : above ∉ ({right} : Finset Tile) := by decide
  have univ : (Finset.univ : Finset Tile) = {left,below,middle,above,right} := rfl
  have eb := below_energy g hw
  have em := middle_energy g hw
  have ea := base_tile_energy g hw above rfl
  have el := base_tile_energy g hw left rfl
  have er := base_tile_energy g hw right rfl
  simp only [xLo,xHi,yLo,yHi,outer,Gap.mid] at ea el er
  have core : localEnergy effectiveWidth g.coreWidth =
      energy (tile g below) (trial g below) + energy (tile g middle) (trial g middle) +
        energy (tile g above) (trial g above) := by
    rw [eb, em, ea, g.trim_gap]
    have l := (axial_inner_cont effectiveWidth g.coreWidth 0 (-1) (-g.half) 0).intervalIntegrable
      (μ := volume) 0 g.coreWidth
    have r := (axial_inner_cont effectiveWidth g.coreWidth 1 1 0 g.half).intervalIntegrable
      (μ := volume) 0 g.coreWidth
    have split0 := intervalIntegral.integral_add l r
    have split1 := intervalIntegral.integral_add (l.add r)
      (intervalIntegrable_const (μ := volume)
        (c := (effectiveWidth-g.half)/effectiveWidth^2) (a := 0) (b := g.coreWidth))
    change (∫ t in 0..g.coreWidth,
      (∫ x in -g.half..0,hEnergy effectiveWidth g.coreWidth 0 (-1) x t) +
      (∫ x in 0..g.half,hEnergy effectiveWidth g.coreWidth 1 1 x t) +
      (effectiveWidth-g.half)/effectiveWidth^2) = _
    rw [split1, split0, intervalIntegral.integral_const]
    simp only [smul_eq_mul,sub_zero]
    ring
  have margins : energy (tile g left) (trial g left) + energy (tile g right) (trial g right) =
      (g.width-g.coreWidth)/effectiveWidth := by
    rw [el,er]
    unfold Gap.width Gap.innerLo Gap.innerHi Gap.coreWidth
    unfold Gap.width trimmedFraction effectiveWidth
    ring
  rw [univ,Finset.sum_insert nL,Finset.sum_insert nB,Finset.sum_insert nM,
    Finset.sum_insert nA,Finset.sum_singleton]
  change _ = localEnergy effectiveWidth g.coreWidth + (g.width-g.coreWidth)/effectiveWidth
  linear_combination -core + margins

end

end KiwiLean.R400.RadialStarTiles
