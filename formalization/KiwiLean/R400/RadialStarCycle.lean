import KiwiLean.R400.RadialStarGapFlux
import KiwiLean.R400.RadialStarAngles
import KiwiLean.R400.RadialStarEnergyVariation
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Cyclic gluing and the actual finite flux-energy comparison

Tile tests match on five-piece interfaces within each gap; their exterior
angular traces match across consecutive gaps, including the angular wrap.
The signed angular Green terms cancel by the finite cyclic permutation.
Clipping preserves all these test conditions, so the summed rectangle
pairing proves the trace-14 lower bound for the actual trial energy.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Interval Topology

namespace KiwiLean.R400.RadialStarTiles

open RadialStarAngles RadialStarDomain RadialStarEnergy RadialStarFlux
open RadialStarEnergyVariation RadialStarClip
open Tile

noncomputable section

private theorem rotate_end_angle {n : ℕ} (hn : 0 < n) (θ : Fin (n+1) → ℝ)
    (full : θ (Fin.last n) = θ 0 + 2*Real.pi) (i : Fin n) :
    θ i.succ = θ (finRotate n i).castSucc ∨
      θ i.succ = θ (finRotate n i).castSucc + 2*Real.pi := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  by_cases last : i = Fin.last k
  · subst i
    right
    simpa [finRotate_last] using full
  · left
    have h : i < Fin.last k := lt_of_le_of_ne (Fin.le_last i) last
    have eq : i.succ = (finRotate (k+1) i).castSucc := by
      apply Fin.ext
      rw [Fin.val_castSucc, finRotate_apply, Fin.val_add_one_of_lt h]
      rfl
    exact congrArg θ eq

private theorem j_on_outer {L : ℝ} {marks : Finset ℂ} (top : outer < L)
    (x y : ℝ) (hx : x ∈ Icc radialMargin outer) :
    j (x,y) ∈ star L marks := by
  rw [j_apply]
  change (point x y).re < L ∧ (0 < (point x y).re ∨ (point x y).im ∉ forbidden marks)
  simp only [point_re,point_im]
  exact ⟨hx.2.trans_lt top,Or.inl (radialMargin_pos.trans_le hx.1)⟩

private theorem j_add_turn (x y : ℝ) : j (x,y+2*Real.pi) = j (x,y)+turn := by
  simp only [j_apply,point,turn]
  push_cast
  ring

private theorem gy_turn {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks))
    (rep : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn) (top : outer < L)
    (x y : ℝ) (hx : x ∈ Icc radialMargin outer) :
    gy φ (x,y+2*Real.pi) = gy φ (x,y) := by
  simp only [gy]
  rw [j_add_turn,deriv_turn an rep (j_on_outer top x y hx)]

private theorem normalized_turn {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (rep : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn) (top : outer < L)
    (W x y : ℝ) (hx : x ∈ Icc radialMargin outer) :
    normalized φ W (x,y+2*Real.pi) = normalized φ W (x,y) := by
  simp only [normalized,j_add_turn,rep _ (j_on_outer (marks := marks) top x y hx),
    Complex.add_re,turn_re,add_zero]

private theorem intervals_add {n : ℕ} (θ : Fin (n+1) → ℝ) {g : ℝ → ℝ}
    (cont : Continuous g) :
    (∑ i : Fin n, ∫ y in θ i.castSucc..θ i.succ, g y) = ∫ y in θ 0..θ (Fin.last n), g y := by
  let G : Fin (n+1) → ℝ := fun j => ∫ y in θ 0..θ j, g y
  have term (i : Fin n) : (∫ y in θ i.castSucc..θ i.succ, g y) = G i.succ - G i.castSucc := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable (μ := volume) (θ 0) (θ i.castSucc))
      (cont.intervalIntegrable (μ := volume) (θ i.castSucc) (θ i.succ))
    dsimp only [G]
    linarith
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  have s1 := Fin.sum_univ_succ G
  have s2 := Fin.sum_univ_castSucc G
  have e : (∑ i : Fin n, G i.succ) - (∑ i : Fin n, G i.castSucc) =
      G (Fin.last n)-G 0 := by linarith
  rw [e]
  simp [G]

def AngularGlue {marks : Finset ℂ} (P : Partition marks)
    (v : Fin P.q → Tile → (ℝ×ℝ) → ℝ) : Prop :=
  ∀ i x, x ∈ Icc radialMargin outer →
    v i right (x,(P.gap i).high) =
      v (finRotate P.q i) left (x,(P.gap (finRotate P.q i)).low)

theorem trial_angularGlue {marks : Finset ℂ} (P : Partition marks) :
    AngularGlue P (fun i => trial (P.gap i)) := by
  intro i x hx
  rfl

theorem cyclic_flux {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks))
    (rep : ∀ z ∈ star L marks, φ (z+turn) = φ z+turn) (top : outer < L)
    (P : Partition marks) (v : Fin P.q → Tile → (ℝ×ℝ) → ℝ)
    (smooth : ∀ i t, ContDiffOn ℝ 1 (v i t) (j ⁻¹' star L marks))
    (mt : ∀ i, Matches (P.gap i) (v i)) (glue : AngularGlue P v) :
    (∑ i : Fin P.q, gapPair φ (P.gap i) (v i)) = 2*Real.pi := by
  have raw (i : Fin P.q) := gap_pair_flux an top (P.gap i) (P.width_le i)
    (P.gap_clear i) (v i) (smooth i) (mt i)
  let r : Fin P.q ≃ Fin P.q := finRotate P.q
  let G : Fin P.q → ℝ := fun i => yFace φ (v i left) (P.gap i).low radialMargin outer
  have side (i : Fin P.q) :
      yFace φ (v i right) (P.gap i).high radialMargin outer = G (r i) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have lo : radialMargin ≤ outer := by unfold outer effectiveWidth; linarith
    rw [uIcc_of_le lo] at hx
    change v i right (x,(P.gap i).high) * gy φ (x,(P.gap i).high) =
      v (r i) left (x,(P.gap (r i)).low) * gy φ (x,(P.gap (r i)).low)
    rw [glue i x hx]
    rcases rotate_end_angle P.positive P.θ P.fullTurn i with w | w
    · rw [show (P.gap i).high = (P.gap (r i)).low from w]
    · rw [show (P.gap i).high = (P.gap (r i)).low+2*Real.pi from w, gy_turn an rep top x _ hx]
  have totalTop :
      (∑ i : Fin P.q, ∫ y in (P.gap i).low..(P.gap i).high, gx φ (outer,y)) = 2*Real.pi := by
    change (∑ i : Fin P.q, ∫ y in P.θ i.castSucc..P.θ i.succ, gx φ (outer,y)) = _
    rw [intervals_add P.θ (gx_on_outer_cont an top), P.fullTurn]
    exact top_edge_flux an rep outer (P.θ 0) (by unfold outer effectiveWidth; linarith [radialMargin_pos]) top
  simp_rw [raw, side]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, totalTop, r.sum_comp G]
  change 2*Real.pi + (∑ i, G i) - ∑ i, G i = _
  ring

private theorem xTop_tile (g : Gap) (hw : g.width ≤ 2*Real.pi) {i : Tile} {y : ℝ}
    (hy : y ∈ Icc (yLo g i) (yHi g i)) :
    (xHi g i,y) ∈ tile g i := by
  exact ⟨⟨(tile_nonempty_bounds g hw i).1,hy.1⟩,⟨le_rfl,hy.2⟩⟩

private theorem xBottom_tile (g : Gap) (hw : g.width ≤ 2*Real.pi) {i : Tile} {y : ℝ}
    (hy : y ∈ Icc (yLo g i) (yHi g i)) :
    (xLo g i,y) ∈ tile g i := by
  exact ⟨⟨le_rfl,hy.1⟩,⟨(tile_nonempty_bounds g hw i).1,hy.2⟩⟩

private theorem yLo_tile (g : Gap) (hw : g.width ≤ 2*Real.pi) {i : Tile} {x : ℝ}
    (hx : x ∈ Icc (xLo g i) (xHi g i)) :
    (x,yLo g i) ∈ tile g i := by
  exact ⟨⟨hx.1,le_rfl⟩,⟨hx.2,(tile_nonempty_bounds g hw i).2⟩⟩

private theorem yHi_tile (g : Gap) (hw : g.width ≤ 2*Real.pi) {i : Tile} {x : ℝ}
    (hx : x ∈ Icc (xLo g i) (xHi g i)) :
    (x,yHi g i) ∈ tile g i := by
  exact ⟨⟨hx.1,(tile_nonempty_bounds g hw i).2⟩,⟨hx.2,le_rfl⟩⟩

theorem matches_vary (g : Gap) (hw : g.width ≤ 2*Real.pi) {v : Tile → R2 → ℝ}
    (mt : Matches g v) {u : R2 → ℝ}
    (rng : ∀ i p, p ∈ tile g i → u p ∈ Icc (0:ℝ) 1) {e : ℝ} (he : 0 < e) :
    Matches g (fun i => vary (v i) u e) := by
  constructor
  · intro y hy
    exact vary_one he (mt.leftTop y hy) (rng left _ (xTop_tile g hw hy)).2
  · intro y hy
    exact vary_one he (mt.rightTop y hy) (rng right _ (xTop_tile g hw hy)).2
  · intro y hy
    exact vary_one he (mt.aboveTop y hy) (rng above _ (xTop_tile g hw hy)).2
  · intro y hy
    exact vary_zero he (mt.leftBottom y hy) (rng left _ (xBottom_tile g hw hy)).1
  · intro y hy
    exact vary_zero he (mt.rightBottom y hy) (rng right _ (xBottom_tile g hw hy)).1
  · intro y hy
    exact vary_zero he (mt.coreBottom y hy) (rng below _ (xBottom_tile g hw hy)).1
  · intro x hx
    exact vary_zero he (mt.coreLeft x hx) (rng below _ (yLo_tile g hw hx)).1
  · intro x hx
    exact vary_zero he (mt.coreRight x hx) (rng below _ (yHi_tile g hw hx)).1
  · intro y hy; simp only [vary,unclip,mt.lowerSeam y hy]
  · intro y hy; simp only [vary,unclip,mt.upperSeam y hy]
  · intro x hx; simp only [vary,unclip,mt.midLeft x hx]
  · intro x hx; simp only [vary,unclip,mt.upperLeft x hx]
  · intro x hx; simp only [vary,unclip,mt.midRight x hx]
  · intro x hx; simp only [vary,unclip,mt.upperRight x hx]

theorem angularGlue_vary {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ} {W : ℝ}
    (rep : ∀ z ∈ star L marks, φ (z+turn)=φ z+turn) (top : outer < L)
    (P : Partition marks) {v : Fin P.q → Tile → R2 → ℝ}
    (glue : AngularGlue P v) (e : ℝ) :
    AngularGlue P (fun i t => vary (v i t) (normalized φ W) e) := by
  intro i x hx
  change clip e ((1+e)*v i right (x,(P.gap i).high) -
    e*normalized φ W (x,(P.gap i).high)) =
      clip e ((1+e)*v (finRotate P.q i) left (x,(P.gap (finRotate P.q i)).low) -
        e*normalized φ W (x,(P.gap (finRotate P.q i)).low))
  rw [glue i x hx]
  rcases rotate_end_angle P.positive P.θ P.fullTurn i with w | w
  · rw [show (P.gap i).high = (P.gap (finRotate P.q i)).low from w]
  · rw [show (P.gap i).high = (P.gap (finRotate P.q i)).low+2*Real.pi from w,
      normalized_turn rep top W x _ hx]

end

end KiwiLean.R400.RadialStarTiles
