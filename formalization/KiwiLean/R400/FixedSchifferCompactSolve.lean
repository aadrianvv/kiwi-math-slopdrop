import KiwiLean.R400.FixedSchifferTorusInputBound
import KiwiLean.R400.FixedSchifferFourierSolve
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith

/-!
# A small compact C² coefficient on the physical Goldberg disk is solvable

The actual first and mixed coordinate derivatives of a compactly
supported C² profile vanish outside its support, so both it and
the required mixed auxiliary profile have matching zero sides.
The previous checked mixed Fourier norm bound and periodic source
solve then produce a genuine small correction of the physical disk.
-/

namespace KiwiLean.R400.FixedSchifferCompactSolve

open Complex Set Filter Metric
open scoped Topology ContDiff NNReal
open FixedSchifferAxisFourier FixedSchifferFourierWeight FixedSchifferPeriodize FixedSchifferRectangleFourier
open FixedSchifferFourierSolve FixedSchifferTorusReadout FixedSchifferTorusInputBound
open FixedSchifferStraighteningControl FixedSchifferSmallSourceChange
noncomputable section

def realPartialX (F : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ := fderiv ℝ F p (1,0)
def realPartialY (F : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ := fderiv ℝ F p (0,1)

def mixedAuxProfile (F : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  (F p+twoPi⁻¹*realPartialX F p)+
    twoPi⁻¹*(realPartialY F p+twoPi⁻¹*realPartialY (realPartialX F) p)

private theorem partialX_contDiff {F : ℝ×ℝ→ℂ} (c : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (realPartialX F) :=
  (ContinuousLinearMap.apply ℝ ℂ ((1:ℝ),0)).contDiff.comp (c.fderiv_right (by norm_num))

private theorem partialY_contDiff {F : ℝ×ℝ→ℂ} (c : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (realPartialY F) :=
  (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),1)).contDiff.comp (c.fderiv_right (by norm_num))

private theorem partialY_continuous {F : ℝ×ℝ→ℂ} (c : ContDiff ℝ 1 F) :
    Continuous (realPartialY F) :=
  (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),1)).continuous.comp (c.continuous_fderiv one_ne_zero)

private theorem has_x_partial {F : ℝ×ℝ→ℂ} {x y : ℝ} (df : DifferentiableAt ℝ F (x,y)) :
    HasDerivAt (fun t : ℝ => F (t,y)) (realPartialX F (x,y)) x := by
  have dx : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact df.hasFDerivAt.comp_hasDerivAt x dx

private theorem has_y_partial {F : ℝ×ℝ→ℂ} {x y : ℝ} (df : DifferentiableAt ℝ F (x,y)) :
    HasDerivAt (fun t : ℝ => F (x,t)) (realPartialY F (x,y)) y := by
  have dy : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact df.hasFDerivAt.comp_hasDerivAt y dy

private theorem partials_zero_off {K : Set (ℝ×ℝ)} (closed : IsClosed K) {F : ℝ×ℝ→ℂ}
    (supported : ∀ p∉K, F p=0) {p : ℝ×ℝ} (off : p∉K) :
    realPartialX F p=0 ∧ realPartialY F p=0 := by
  have near : F =ᶠ[nhds p] (fun _ => (0:ℂ)) := by
    filter_upwards [closed.isOpen_compl.mem_nhds off] with q hq
    exact supported q hq
  have eq := near.fderiv_eq (𝕜:=ℝ)
  simp only [fderiv_const_apply] at eq
  simp only [realPartialX,realPartialY,eq,zero_apply,and_self]

theorem exists_small_beltrami_solution_of_compact_Ctwo
    {F : ℝ×ℝ→ℂ} {K : Set (ℝ×ℝ)} {L R M : ℝ}
    (Lpos : 0<L) (size : 2*R<L) (c : ContDiff ℝ 2 F)
    (closed : IsClosed K) (support : ∀ p∉K, F p=0)
    (inside : K ⊆ Ioo (-(1/2):ℝ) (1/2) ×ˢ Ioo (-(1/2):ℝ) (1/2))
    (Mnon : 0≤M)
    (auxBound : ∀ x∈Icc (-(1/2):ℝ) (1/2), ∀ y∈Icc (-(1/2):ℝ) (1/2),
      ‖mixedAuxProfile F (x,y)‖≤M)
    (small : ‖inverseWeights‖*M<1/3) :
    ∃ (h : ℂ→ℂ) (k : ℝ≥0), k<1 ∧ (k:ℝ)≤3*‖inverseWeights‖*M ∧ h 0=0 ∧
      LipschitzWith k h ∧ Differentiable ℝ h ∧
      ∀ z∈ball (0:ℂ) R,
        wirtingerBar (fderiv ℝ (bend h) z)=
          F (z.re/L,z.im/L)*wirtinger (fderiv ℝ (bend h) z) := by
  let a : ℝ := -(1/2)
  let f : ℝ→ℝ→ℂ := fun x y => F (x,y)
  let fx : ℝ→ℝ→ℂ := fun x y => realPartialX F (x,y)
  let fy : ℝ→ℝ→ℂ := fun x y => realPartialY F (x,y)
  let fxy : ℝ→ℝ→ℂ := fun x y => realPartialY (realPartialX F) (x,y)
  have cX := partialX_contDiff c
  have cY := partialY_contDiff c
  have cf : Continuous f.uncurry := c.continuous
  have cx : Continuous fx.uncurry := cX.continuous
  have cy : Continuous fy.uncurry := cY.continuous
  have cxy : Continuous fxy.uncurry := partialY_continuous cX
  have fOff (p : ℝ×ℝ) (hp : p∉K) :
      F p=0 ∧ realPartialX F p=0 ∧ realPartialY F p=0 ∧ realPartialY (realPartialX F) p=0 := by
    obtain ⟨x0,y0⟩ := partials_zero_off closed support hp
    have fXOff (u : ℝ×ℝ) (hu : u∉K) : realPartialX F u=0 :=
      (partials_zero_off closed support hu).1
    exact ⟨support p hp,x0,y0,(partials_zero_off closed fXOff hp).2⟩
  have edge (p : ℝ×ℝ) (hp : p.1=a ∨ p.1=a+1 ∨ p.2=a ∨ p.2=a+1) : p∉K := by
    intro pK
    have hin := inside pK
    rcases hp with h | h | h | h
    · dsimp [a] at h
      linarith [hin.1.1]
    · dsimp [a] at h
      linarith [hin.1.2]
    · dsimp [a] at h
      linarith [hin.2.1]
    · dsimp [a] at h
      linarith [hin.2.2]
  have zeroX (y : ℝ) : f a y=0 ∧ f (a+1) y=0 :=
    ⟨(fOff (a,y) (edge _ (Or.inl rfl))).1,(fOff (a+1,y) (edge _ (Or.inr (Or.inl rfl)))).1⟩
  have zeroY (x : ℝ) : f x a=0 ∧ f x (a+1)=0 :=
    ⟨(fOff (x,a) (edge _ (Or.inr (Or.inr (Or.inl rfl))))).1,
     (fOff (x,a+1) (edge _ (Or.inr (Or.inr (Or.inr rfl))))).1⟩
  have zeroXY (x : ℝ) : fx x a=0 ∧ fx x (a+1)=0 :=
    ⟨(fOff (x,a) (edge _ (Or.inr (Or.inr (Or.inl rfl))))).2.1,
     (fOff (x,a+1) (edge _ (Or.inr (Or.inr (Or.inr rfl))))).2.1⟩
  let aux := addScaledX (addScaledX f fx) (addScaledX fy fxy)
  have auxOff (p : ℝ×ℝ) (hp : p∉K) : aux p.1 p.2=0 := by
    obtain ⟨h0,hx,hy,hxy⟩ := fOff p hp
    change mixedAuxProfile F p=0
    simp only [mixedAuxProfile,h0,hx,hy,hxy,mul_zero,add_zero]
  have agree : MatchingSides a f :=
    ⟨fun y => (zeroX y).1.trans (zeroX y).2.symm,fun x => (zeroY x).1.trans (zeroY x).2.symm⟩
  have gAgree : MatchingSides a aux :=
    ⟨fun y => (auxOff (a,y) (edge _ (Or.inl rfl))).trans
      (auxOff (a+1,y) (edge _ (Or.inr (Or.inl rfl)))).symm,
      fun x => (auxOff (x,a) (edge _ (Or.inr (Or.inr (Or.inl rfl))))).trans
        (auxOff (x,a+1) (edge _ (Or.inr (Or.inr (Or.inr rfl))))).symm⟩
  obtain ⟨abs,cb⟩ := controlled_torus_l1_of_mixed_derivatives cf cx cy cxy
    (fun x y => has_x_partial (c.differentiable (by norm_num) (x,y)))
    (fun x y => has_y_partial (c.differentiable (by norm_num) (x,y)))
    (fun x y => has_y_partial (cX.differentiable one_ne_zero (x,y)))
    zeroX zeroY zeroXY agree gAgree
  have auxCell (x : ℝ) (hx : x∈Cell a) (y : ℝ) (hy : y∈Cell a) : ‖aux x y‖≤M := by
    have e : a+1=1/2 := by dsimp [a]; norm_num
    change x∈Icc a (a+1) at hx
    change y∈Icc a (a+1) at hy
    rw [e] at hx hy
    exact auxBound x hx y hy
  let A := torusCoefficients (periodize cf agree) abs
  have ALe : ‖A‖≤‖inverseWeights‖*M := cb.trans
    (mul_le_mul_of_nonneg_left (periodize_norm_le _ gAgree Mnon auxCell) (norm_nonneg _))
  let d : ℝ := 2*Real.pi/L
  have dp : 0<d := div_pos (mul_pos (by norm_num) Real.pi_pos) Lpos
  have aSmall := ALe.trans_lt small
  obtain ⟨h,k,ks,kB,h0,lip,dh,solve⟩ := exists_small_periodic_beltrami_solution dp A aSmall
  have kQ : (k:ℝ)≤3*‖A‖ := kB.trans <|
    (div_le_iff₀ (by linarith : 0<1-‖A‖)).2 (by
      have e : (2:ℝ)≤3*(1-‖A‖) := by linarith
      have out := mul_le_mul_of_nonneg_right e (norm_nonneg A)
      nlinarith)
  refine ⟨h,k,ks,?_,h0,lip,dh,?_⟩
  · rw [mul_assoc]
    exact kQ.trans (mul_le_mul_of_nonneg_left ALe (by norm_num))
  · intro z hz
    have hzR : ‖z‖<R := by simpa only [mem_ball,dist_zero_right] using hz
    have xC : z.re/L∈Cell a := by
      have h := abs_lt.mp ((abs_re_le_norm z).trans_lt hzR)
      exact ⟨(le_div_iff₀ Lpos).2 (by dsimp [a]; linarith),
        (div_le_iff₀ Lpos).2 (by dsimp [a]; linarith)⟩
    have yC : z.im/L∈Cell a := by
      have h := abs_lt.mp ((abs_im_le_norm z).trans_lt hzR)
      exact ⟨(le_div_iff₀ Lpos).2 (by dsimp [a]; linarith),
        (div_le_iff₀ Lpos).2 (by dsimp [a]; linarith)⟩
    have read : seriesValue d A z = F (z.re/L,z.im/L) := by
      rw [seriesValue,show d=2*Real.pi/L from rfl]
      rw [readout_torus_coefficients _ abs Lpos.ne']
      exact periodize_cell_value cf agree xC yC
    rw [← read]
    exact solve z

end
end KiwiLean.R400.FixedSchifferCompactSolve
