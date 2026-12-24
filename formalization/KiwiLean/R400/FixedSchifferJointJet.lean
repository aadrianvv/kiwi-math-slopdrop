import KiwiLean.R400.FixedSchifferMixedJetProduct

/-!
# Joint C² regularity bounds every spatial partial uniformly on a compact collar

A compact tube around the initial slice keeps the parameter and
all spatial points in the genuine C² domain. Evaluation of the
joint differential at coordinate tangent vectors gives the actual
slice derivatives, including the mixed derivative. Compactness
bounds all four quantities used in the Fourier input norm.
-/

namespace KiwiLean.R400.FixedSchifferJointJet

open Complex Set Metric Filter
open scoped Topology ContDiff
open FixedSchifferMixedJetProduct FixedSchifferCompactSolve
noncomputable section

def jointX (F : ℝ × Plane→ℂ) (p : ℝ × Plane) : ℂ :=
  fderiv ℝ F p (0,(1,0))

def jointY (F : ℝ × Plane→ℂ) (p : ℝ × Plane) : ℂ :=
  fderiv ℝ F p (0,(0,1))

private theorem slice_direction {F : ℝ × Plane→ℂ} {t : ℝ} {p : Plane}
    (d : DifferentiableAt ℝ F (t,p)) (v : Plane) :
    fderiv ℝ (fun x : Plane => F (t,x)) p v=fderiv ℝ F (t,p) (0,v) := by
  have part : HasFDerivAt (fun u : Plane => (t,u))
      ((0 : Plane→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p :=
    (hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id p)
  have hd := d.hasFDerivAt.comp p part
  change HasFDerivAt (fun x : Plane => F (t,x)) _ p at hd
  rw [hd.fderiv]
  rfl

theorem uniform_slice_mixed_jet_bound {F : ℝ × Plane→ℂ} {K : Set Plane}
    (compact : IsCompact K) (initial : ∀ p∈K, ContDiffAt ℝ 2 F (0,p)) :
    ∃ δ N : ℝ, 0<δ ∧ 0≤N ∧ ∀ t : ℝ, |t|≤δ → ∀ p∈K,
      ContDiffAt ℝ 2 (fun u : Plane => F (t,u)) p ∧
      MixedJetBound (fun u : Plane => F (t,u)) p N := by
  let U := {q : ℝ × Plane | ContDiffAt ℝ 2 F q}
  have op : IsOpen U := isOpen_iff_mem_nhds.2 (fun q (hq : ContDiffAt ℝ 2 F q) =>
    hq.eventually (by norm_num))
  have slice : ({(0:ℝ)} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    have eq : t=0 := ht
    subst t
    exact initial p hp
  obtain ⟨O,V,oO,_,ho,hv,tube⟩ := generalized_tube_lemma isCompact_singleton compact op slice
  obtain ⟨r,rpos,rSubset⟩ := Metric.mem_nhds_iff.1 (oO.mem_nhds (ho (mem_singleton (0:ℝ))))
  let δ := r/2
  have δpos : 0<δ := by dsimp [δ]; positivity
  let B := closedBall (0:ℝ) δ ×ˢ K
  have Bcompact : IsCompact B := (isCompact_closedBall (0:ℝ) δ).prod compact
  have Bsub : B ⊆ U := by
    intro q hq
    exact tube ⟨rSubset (mem_ball.mpr ((mem_closedBall.mp hq.1).trans_lt (by dsimp [δ]; linarith))),
      hv hq.2⟩
  have cf : ContDiffOn ℝ 2 F U := fun q hq => (show ContDiffAt ℝ 2 F q from hq).contDiffWithinAt
  have cX : ContDiffOn ℝ 1 (jointX F) U :=
    (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),((1:ℝ),0))).contDiff.comp_contDiffOn
      (cf.fderiv_of_isOpen op (by norm_num))
  have cY : ContDiffOn ℝ 1 (jointY F) U :=
    (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),((0:ℝ),1))).contDiff.comp_contDiffOn
      (cf.fderiv_of_isOpen op (by norm_num))
  have cXY : ContinuousOn (jointY (jointX F)) U :=
    (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),((0:ℝ),1))).continuous.comp_continuousOn
      (cX.continuousOn_fderiv_of_isOpen op le_rfl)
  let size : ℝ × Plane→ℝ := fun q =>
    max ‖F q‖ (max ‖jointX F q‖ (max ‖jointY F q‖ ‖jointY (jointX F) q‖))
  have sizeC : ContinuousOn size U :=
    cf.continuousOn.norm.sup' (cX.continuousOn.norm.sup' (cY.continuousOn.norm.sup' cXY.norm))
  have image := (Bcompact.image_of_continuousOn (sizeC.mono Bsub)).isBounded
  obtain ⟨M,hM⟩ := image.exists_norm_le
  let N := max M 0
  refine ⟨δ,N,δpos,le_max_right _ _,?_⟩
  intro t ht p hp
  have qB : (t,p)∈B := ⟨by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht,hp⟩
  have qU := Bsub qB
  have NBound : size (t,p)≤N := (le_abs_self _).trans
    ((by simpa only [Real.norm_eq_abs] using hM _ ⟨(t,p),qB,rfl⟩ : |size (t,p)|≤M).trans
      (le_max_left _ _))
  have df := (show ContDiffAt ℝ 2 F (t,p) from qU).differentiableAt (by norm_num)
  have dx := (cX.contDiffAt (op.mem_nhds qU)).differentiableAt one_ne_zero
  let Fₜ : Plane→ℂ := fun u => F (t,u)
  have xEq : realPartialX Fₜ p=jointX F (t,p) := slice_direction df (1,0)
  have yEq : realPartialY Fₜ p=jointY F (t,p) := slice_direction df (0,1)
  have mixedEq : realPartialY (realPartialX Fₜ) p=jointY (jointX F) (t,p) := by
    have approach : ContinuousAt (fun p : Plane => (t,p)) p := by fun_prop
    have prox : ∀ᶠ u in nhds p, (t,u)∈U := approach.eventually (op.mem_nhds qU)
    have eq : realPartialX Fₜ =ᶠ[nhds p] (fun u => jointX F (t,u)) := by
      filter_upwards [prox] with u hu
      exact slice_direction ((show ContDiffAt ℝ 2 F (t,u) from hu).differentiableAt (by norm_num)) (1,0)
    change fderiv ℝ (realPartialX Fₜ) p (0,1)=_
    rw [eq.fderiv_eq (𝕜:=ℝ)]
    exact slice_direction dx (0,1)
  have cm : ContDiffAt ℝ 2 (fun u : Plane => (t,u)) p := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨(show ContDiffAt ℝ 2 F (t,p) from qU).comp p cm,?_⟩
  change MixedJetBound Fₜ p N
  unfold MixedJetBound
  rw [xEq,yEq,mixedEq]
  exact ⟨(le_max_left _ _).trans NBound,(le_max_left _ _).trans ((le_max_right _ _).trans NBound),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans NBound)),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans NBound))⟩

end
end KiwiLean.R400.FixedSchifferJointJet
