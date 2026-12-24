import KiwiLean.R404.Dec24ShapeFiniteTail
import KiwiLean.R404.Dec24ShapeTailArithmetic
/-! Passage from the bounded-link integer skeleton to all real radii K R
and compact original mass caps V R^d, with constants independent of K,R. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory Filter
open scoped ENNReal Classical Topology
theorem capped_radius_from_local {b D v:ℝ}(bp:0<b)(Dp:0≤D)(vp:0≤v):
    ∃C:ℝ,0≤C ∧ ∀R:ℝ,2≤R→∀p:Set.Icc (0:ℝ) 1,
      (siteLaw p).real (annularLight (5*⌊R⌋₊) ⌈b*(⌊R⌋₊:ℝ)^volumeExponent⌉₊)≤(200000:ℝ)⁻¹ →
      (siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊)≤D*R^(-armExponent)→∀K:ℝ,1≤K→
        (siteLaw p).real {ω:Config|ENNReal.ofReal (K*R)≤clusterRadius ω ∧
          clusterVolume ω≤((⌊v*R^volumeExponent⌋₊:ℕ):ℕ∞)}≤C*R^(-armExponent)*Real.exp (-(shapeRate*K)):=by
  let G:ℕ:=⌈v*2^volumeExponent/b⌉₊
  let A:=2*(200000:ℝ)^G*D
  let C:=max A (D*Real.exp (shapeRate*404))
  have A0:0≤A:=by dsimp [A];positivity
  refine ⟨C,A0.trans (le_max_left _ _),?_⟩
  intro R two p tiny root K kp
  let H:=⌊R⌋₊
  let k:=⌈b*(H:ℝ)^volumeExponent⌉₊
  let V:=⌊v*R^volumeExponent⌋₊
  have rp:0<R:=by linarith
  have hp:0<H:=Nat.floor_pos.mpr (by linarith)
  have HR:(H:ℝ)≤R:=Nat.floor_le rp.le
  have rz:0<R^(-armExponent):=Real.rpow_pos_of_pos rp _
  have cap:V<(G+1)*k:=floor_cap vp bp two
  have rootSub:{ω:Config|ENNReal.ofReal (K*R)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}⊆fullPlaneArm 0 H:=by
    rw [origin_fullPlaneArm_eq_radius hp]
    intro ω h
    have hKR : (H:ℝ≥0∞)≤ENNReal.ofReal (K*R) :=by
      have kr:R≤K*R:=by nlinarith only [mul_le_mul_of_nonneg_right kp rp.le]
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (HR.trans kr)
    exact hKR.trans h.1
  by_cases long:404≤K
  · let m:=⌊K/202⌋₊
    have ms:(m:ℝ)≤K/202:=Nat.floor_le (by positivity)
    have num:((101*(m+1)+2:ℕ):ℝ)≤K:=by push_cast;linarith
    have room:((coarseReach H m):ℝ)≤K*R:=by
      unfold coarseReach;push_cast at num ⊢
      calc
        _ ≤ (H:ℝ)*K:=mul_le_mul_of_nonneg_left num (Nat.cast_nonneg _)
        _ ≤ K*R:=by rw [mul_comm];exact mul_le_mul_of_nonneg_left HR (by linarith)
    have sub:{ω:Config|ENNReal.ofReal (K*R)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}⊆
        {ω:Config|((coarseReach H m:ℕ):ℝ≥0∞)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}:=by
      intro ω h
      have low:((coarseReach H m:ℕ):ℝ≥0∞)≤ENNReal.ofReal (K*R):=by
        simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal room
      exact ⟨low.trans h.1,h.2⟩
    have big:0≤(200000:ℝ)^G:=by positivity
    calc
      _ ≤ (200000:ℝ)^G*(1/2:ℝ)^m*(siteLaw p).real (fullPlaneArm 0 H):=
        (measureReal_mono sub).trans (finite_exponential_tail hp cap p tiny)
      _ ≤ (200000:ℝ)^G*(2*Real.exp (-(shapeRate*K)))*(D*R^(-armExponent)):=
        mul_le_mul (mul_le_mul_of_nonneg_left (half_floor K) big) root measureReal_nonneg (by positivity)
      _ = A*R^(-armExponent)*Real.exp (-(shapeRate*K)):=by dsimp [A];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) rz.le) (Real.exp_pos _).le
  · have exp:1≤Real.exp (shapeRate*404)*Real.exp (-(shapeRate*K)):=by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_nonneg shapeRate_pos.le (sub_nonneg.mpr (le_of_not_ge long))]
    calc
      _ ≤ D*R^(-armExponent):=(measureReal_mono rootSub).trans root
      _ ≤ (D*R^(-armExponent))*(Real.exp (shapeRate*404)*Real.exp (-(shapeRate*K))):=
        (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left exp (mul_nonneg Dp rz.le))
      _ = (D*Real.exp (shapeRate*404))*R^(-armExponent)*Real.exp (-(shapeRate*K)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) rz.le) (Real.exp_pos _).le
#print axioms capped_radius_from_local
end KiwiLean.R404.Triangular.Shape
