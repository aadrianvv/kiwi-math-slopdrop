import KiwiLean.R400.FixedCompactBasedLift
import KiwiLean.R400.FixedCompactUpperImages
import KiwiLean.R400.FixedCompactAnnularChart
import Mathlib.Tactic.Positivity

/-!
# Actual contour bounds for the normalized fixed-count family

One noncusp winding anchor bounds the lifted basepoint. The two-point
Schwarz lemma transports compactness to the entire chosen contour;
the actual theta projection and f=1/(1−(f−1)/f) then bound the original
functions on that contour, and in fact keeps them in a fixed compact
set away from both punctures. The compact set depends only on the radii.
-/

namespace KiwiLean.R400.FixedCountContourBound

open Complex Set Metric unitInterval UpperHalfPlane
open FixedMarkedFactorization FixedBoundaryCrossing FixedCuspAnchor FixedCompactBasedLift
open FixedCompactUpperImages FixedCompactAnnularChart ThetaLambdaCovering ThetaLambdaLaw

noncomputable section

theorem fixed_count_contour_lands_in_puncture_free_compact {R r : ℝ}
    (large : 39<R) (rOne : 1<r) (rR : r<R) :
    ∃ B : Set ℂ, IsCompact B ∧ (∀ w∈B, w≠0 ∧ w≠1) ∧
      ∀ {f : ℂ→ℂ} {a b c : ℂ}, MarkedData R f a b c →
        ∀ z : ℂ, ‖z‖=r → f z∈B := by
  let Ksrc := chartCircle R 23 '' angleRange
  let Q := chartCircle R r '' angleRange
  have angC : IsCompact angleRange := isCompact_Icc
  have angN : angleRange.Nonempty :=
    ⟨0,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩
  have pc : IsCompact Ksrc := angC.image (chartCircle_continuous R 23)
  have qc : IsCompact Q := angC.image (chartCircle_continuous R r)
  have sourceMore : 23<R := by linarith
  have srcUp (p : ℂ) (hp : p∈Ksrc) : 0<p.im := by
    obtain ⟨a,_,rfl⟩ := hp
    exact chartCircle_upper (by norm_num) sourceMore
  have qUp (q : ℂ) (hq : q∈Q) : 0<q.im := by
    obtain ⟨a,_,rfl⟩ := hq
    exact chartCircle_upper rOne rR
  obtain ⟨K,kc,normalize⟩ := exists_compact_based_analytic_theta_lifts
  let Kℂ := ((↑) : ℍ→ℂ) '' K
  have kcc : IsCompact Kℂ := kc.image UpperHalfPlane.continuous_coe
  have targetUp (p : ℂ) (hp : p∈Kℂ) : 0<p.im := by
    obtain ⟨q,_,rfl⟩ := hp
    exact q.im_pos
  obtain ⟨C,cc,cUp,compactImages⟩ :=
    uniform_compact_upper_images pc qc kcc (angN.image _) (angN.image _) srcUp qUp targetUp
  let recover : ℂ→ℂ := fun τ => (1-thetaLambda τ)⁻¹
  have cRec : ContinuousOn recover C := by
    intro τ hτ
    have u := cUp τ hτ
    have theta := thetaLambda_analyticAt u
    have nz : 1-thetaLambda τ≠0 := sub_ne_zero.mpr (Ne.symm (thetaLambdaData.avoids τ u).2)
    exact ((analyticAt_const.sub theta).inv nz).continuousAt.continuousWithinAt
  refine ⟨recover '' C,cc.image_of_continuousOn cRec,?_,?_⟩
  · rintro _ ⟨τ,hτ,rfl⟩
    have avoid := thetaLambdaData.avoids τ (cUp τ hτ)
    refine ⟨inv_ne_zero (sub_ne_zero.mpr avoid.2.symm),?_⟩
    intro e
    have eq : 1-thetaLambda τ=1 := by
      simpa only [recover,inv_inv,inv_one] using congrArg Inv.inv e
    exact avoid.1 (sub_eq_self.mp eq)
  intro f a b c marks z circle
  have Rone : 1<R := rOne.trans rR
  have noMark (w : ℂ) (hw : w∈annularBand R) : f w≠0 ∧ f w≠1 := by
    have wD : w∈ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; exact hw.2
    refine ⟨?_,?_⟩
    · intro eq
      have wEq := (marks.zeros w wD).1 eq
      exact (not_lt_of_ge (wEq.symm ▸ marks.markA)) hw.1
    · intro eq
      rcases (marks.ones w wD).1 eq with e | e
      · exact (not_lt_of_ge (e.symm ▸ marks.markB)) hw.1
      · exact (not_lt_of_ge (e.symm ▸ marks.markC)) hw.1
  let upperSet := {u : ℂ | 0<u.im}
  let F : ℂ→ℂ := fun τ => transformedF f (outerChart R τ)
  have af : AnalyticOnNhd ℂ F upperSet := by
    intro τ hτ
    have w := outerChart_mem Rone hτ
    have fr := marks.analytic _ (show outerChart R τ∈ball (0:ℂ) R from mem_ball.mpr
      (by rw [dist_zero_right]; exact w.2))
    have nz := (noMark _ w).1
    exact (((fr.sub analyticAt_const).div fr nz).comp (outerChart_analytic hτ))
  have avoids (τ : ℂ) (hτ : τ∈upperSet) : F τ≠0 ∧ F τ≠1 := by
    have omitBoth := noMark _ (outerChart_mem Rone hτ)
    refine ⟨div_ne_zero (sub_ne_zero.mpr omitBoth.2) omitBoth.1,?_⟩
    intro h
    have eq := (div_eq_iff omitBoth.1).1 h
    simp only [one_mul] at eq
    exact one_ne_zero (sub_eq_self.mp eq)
  obtain ⟨t,ht⟩ := actual_fixed_marks_hit_compact_anchor marks
  let θ := 2*Real.pi*(t:ℝ)
  have θRange : θ∈angleRange := by
    refine ⟨?_,?_⟩
    · have t₀ := t.2.1
      dsimp [θ]
      have : 0≤2*Real.pi*(t:ℝ) := by positivity
      linarith [Real.pi_pos]
    · have t₁ := t.2.2
      dsimp [θ]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t₁)]
  let p := chartCircle R 23 θ
  have pIn : p∈Ksrc := ⟨θ,θRange,rfl⟩
  have anchor : F p∈anchorCompact := by
    change transformedF f (outerChart R (chartCircle R 23 θ))∈anchorCompact
    rw [outerChart_at_circle (by norm_num) sourceMore]
    exact ht
  obtain ⟨τ,b,hb,hbValue,τa,τup,read⟩ := normalize
    (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0)
    (srcUp _ pIn) af avoids anchor
  obtain ⟨φ,hφ,project⟩ := circle_covered_by_angleRange circle
  let q := chartCircle R r φ
  have qIn : q∈Q := ⟨φ,hφ,rfl⟩
  have qImage := compactImages τa τup pIn (show τ p∈Kℂ from ⟨b,hb,hbValue⟩) qIn
  have qEq : outerChart R q=z := (outerChart_at_circle rOne rR).trans project
  have readQ : thetaLambda (τ q)=transformedF f z := by
    have h := read (qUp q qIn)
    change thetaLambda (τ q)=transformedF f (outerChart R q) at h
    rwa [qEq] at h
  have nz := (noMark z (by change 1<‖z‖ ∧ ‖z‖<R; rw [circle]; exact ⟨rOne,rR⟩)).1
  have recovery : recover (τ q)=f z := by
    change (1-thetaLambda (τ q))⁻¹=f z
    rw [readQ,transformedF]
    have h : 1-(f z-1)/f z=(f z)⁻¹ := by field_simp [nz]; ring
    rw [h,inv_inv]
  exact ⟨τ q,qImage,recovery⟩

theorem uniform_fixed_count_contour_bound {R r : ℝ} (large : 39<R) (rOne : 1<r) (rR : r<R) :
    ∃ M : ℝ, 0≤M ∧ ∀ {f : ℂ→ℂ} {a b c : ℂ}, MarkedData R f a b c →
      ∀ z : ℂ, ‖z‖=r → ‖f z‖≤M := by
  obtain ⟨B,bc,_,contains⟩ := fixed_count_contour_lands_in_puncture_free_compact large rOne rR
  obtain ⟨M,hM⟩ := bc.isBounded.exists_norm_le
  exact ⟨max M 0,le_max_right _ _,fun h z hz => (hM _ (contains h z hz)).trans (le_max_left _ _)⟩

end
end KiwiLean.R400.FixedCountContourBound
