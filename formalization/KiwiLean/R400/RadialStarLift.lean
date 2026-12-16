import KiwiLean.R400.RadialStarDomain
import KiwiLean.R400.AnnulusMarkedLift

/-!
# Actual marked λ lift over the unwrapped radial-star domain

Use the already checked theta covering, free marking transport and word
diagonalization. The new source is the whole (nonconvex) slit domain, not
the smaller round annulus. Its same actual middle circle supplies the
deck endpoint; uniqueness propagates it over every angular gap.
-/

set_option autoImplicit false

open Set Filter Function unitInterval UpperHalfPlane
open scoped Topology MatrixGroups

namespace KiwiLean.R400.RadialStarLift

open RadialStarDomain ThetaLambdaCovering JacobiProduct ThetaLambdaLaw
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy LambdaMarkedTransport
open BEAnnulus (annularCoordinate annulusBase verticalTurnPath)

noncomputable section

private theorem turn_eq_legacy : turn = StripDeckPeriod.verticalStep := by
  simp [turn, StripDeckPeriod.verticalStep, StripFourier.period]

def shift {L : ℝ} {marks : Finset ℂ} : C(star L marks, star L marks) where
  toFun z := ⟨(z:ℂ)+turn, turn_mem z.2⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

/-- Base point over the actual middle circle, at real coordinate L/2. -/
def middleBase {L : ℝ} (hL : 0 < L) (marks : Finset ℂ) : star L marks :=
  ⟨(L/2 : ℝ), by
    change ((L/2:ℝ):ℂ).re < L ∧ (0 < ((L/2:ℝ):ℂ).re ∨ ((L/2:ℝ):ℂ).im ∉ forbidden marks)
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith, Or.inl (by linarith)⟩⟩

/-- Positive turn at the base point; each point has the safe real coordinate L/2. -/
def middleTurn {L : ℝ} (hL : 0 < L) (marks : Finset ℂ) :
    Path (middleBase hL marks) (shift (middleBase hL marks)) where
  toFun u := ⟨((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ), by
    have re : (((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ)).re = L/2 := by
      simp [Complex.add_re, Complex.mul_re]
    change (((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ)).re < L ∧
      (0 < (((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ)).re ∨
        (((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ)).im ∉ forbidden marks)
    exact ⟨by rw [re]; linarith, Or.inl (by rw [re]; linarith)⟩⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp [middleBase]
  target' := by apply Subtype.ext; simp [middleBase, shift]

/-- It is precisely the already-marked round middle circle, in the new coordinates. -/
theorem coordinate_middleTurn {L : ℝ} (hL : 0 < L) (marks : Finset ℂ) (u : I) :
    coordinate L (middleTurn hL marks u) =
      annularCoordinate (Real.exp (-L))
        (verticalTurnPath (annulusBase (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))) u) := by
  change Complex.exp (((L/2:ℝ):ℂ) + turn*((u:ℝ):ℂ) - (L:ℂ)) =
    Complex.exp (0 + StripDeckPeriod.verticalStep*((u:ℝ):ℂ) +
      ((Real.log (Real.exp (-L))/2:ℝ):ℂ))
  rw [turn_eq_legacy, Real.log_exp]
  push_cast
  congr 1
  ring

/-- Pull back the actual map f along the slit-domain exponential chart. -/
def pullback {L : ℝ} {marks : Finset ℂ}
    (small : ∀ p ∈ marks, ‖p‖ ≤ Real.exp (-L))
    (f : ℂ → ℂ) (an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (complete : ∀ z ∈ Metric.ball (0:ℂ) 1, f z = 0 ∨ f z = 1 → z ∈ marks) :
    C(star L marks, PuncturedPlane) where
  toFun z :=
    ⟨f (coordinate L z), by
      have located := coordinate_mapsTo L marks small z.2
      exact ⟨fun h => located.2 (complete _ located.1 (Or.inl h)),
        fun h => located.2 (complete _ located.1 (Or.inr h))⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have ci : ContinuousAt
        (fun w : star L marks => coordinate L (w:ℂ)) z :=
      (coordinate_analyticAt L z).continuousAt.comp continuous_subtype_val.continuousAt
    exact ContinuousAt.comp (f := fun w : star L marks => coordinate L (w:ℂ))
      (g := f) (x := z) (an _ (coordinate_mapsTo L marks small z.2).1).continuousAt ci

theorem pullback_shift {L : ℝ} {marks : Finset ℂ}
    (small : ∀ p ∈ marks, ‖p‖ ≤ Real.exp (-L))
    (f : ℂ → ℂ) (an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (complete : ∀ z ∈ Metric.ball (0:ℂ) 1, f z = 0 ∨ f z = 1 → z ∈ marks) :
    (pullback small f an complete : star L marks → PuncturedPlane) ∘ shift =
      pullback small f an complete := by
  funext z
  exact Subtype.ext (congrArg f (coordinate_turn L z))

def imageLoop {L : ℝ} {marks : Finset ℂ} (hL : 0 < L)
    (F : C(star L marks, PuncturedPlane))
    (repeatF : (F : star L marks → PuncturedPlane) ∘ shift = F) :
    Path (F (middleBase hL marks)) (F (middleBase hL marks)) :=
  ((middleTurn hL marks).map F.continuous).cast rfl
    (congrFun repeatF (middleBase hL marks)).symm

/-- Actual monodromy propagation on the slit source. A free marking of the
one middle loop, not a deck endpoint at every point, is the input. -/
theorem exists_upper_lift_of_free_star_marking {L : ℝ} {marks : Finset ℂ}
    (hL : 0 < L) (F : C(star L marks, PuncturedPlane))
    (repeatF : (F : star L marks → PuncturedPlane) ∘ shift = F)
    (word : Word) (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0,u) = wordLoop y hy word u)
    (finish : ∀ u, H (1,u) = imageLoop hL F repeatF u)
    (closed : ∀ s, H (s,0) = H (s,1)) :
    ∃ lift : C(star L marks, ℍ), lambdaMap ∘ lift = F ∧
      (lift : star L marks → ℍ) ∘ shift = (fun τ => wordSL word • τ) ∘ lift := by
  let _ : SimplyConnectedSpace (star L marks) := star_simplyConnected hL marks
  let _ : LocallyPathConnectedSpace (star L marks) :=
    (star_open L marks).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let a := middleBase hL marks
  let γ := imageLoop hL F repeatF
  obtain ⟨β, marking⟩ := FreeLoopMarking.exists_connector_of_free_loop_homotopy
    (wordLoop y hy word) γ H start finish closed
  let τ₀ : ℍ := basedConnector β
  obtain ⟨lift, ⟨liftAtBase, factor⟩, _⟩ := existsUnique_lambda_lift F a τ₀ (basedConnector β).2
  let Γ : C(I, ℍ) := ⟨fun u => lift (middleTurn hL marks u),
    lift.continuous.comp (middleTurn hL marks).continuous⟩
  have projects : lambdaMap ∘ Γ = γ := by
    funext u
    exact congrFun factor (middleTurn hL marks u)
  have starts : Γ 0 = τ₀ := by
    change lift (middleTurn hL marks 0) = τ₀
    rw [(middleTurn hL marks).source, liftAtBase]
  have matched : Γ = lambdaMap_isCoveringMap.liftPath γ τ₀
      (γ.source.trans (basedConnector β).2.symm) :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr ⟨projects, starts⟩
  have endpoint : lift (shift a) = wordSL word • lift a := by
    have last : Γ 1 = wordSL word • τ₀ :=
      (congrFun (congrArg DFunLike.coe matched) 1).trans
        (transported_marked_endpoint β γ y hy word marking)
    change lift (middleTurn hL marks 1) = _ at last
    rw [(middleTurn hL marks).target, ← liftAtBase] at last
    exact last
  exact ⟨lift, factor, lift_equivariance_of_endpoint lift.continuous shift.continuous
    (wordSL_smul_continuous word) factor repeatF (funext (lambda_wordSL word)) a endpoint⟩

private def ambientLift {L : ℝ} {marks : Finset ℂ} (lift : C(star L marks, ℍ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ star L marks then ↑(lift ⟨z,hz⟩) else 0

private theorem ambientLift_eq {L : ℝ} {marks : Finset ℂ} (lift : C(star L marks, ℍ))
    {z : ℂ} (hz : z ∈ star L marks) : ambientLift lift z = (lift ⟨z,hz⟩ : ℂ) := by
  classical
  simp [ambientLift, hz]

/-- The normalized holomorphic logarithmic lift on the actual star,
with one positive vertical turn and the exact trace-14 real width. -/
theorem exists_holomorphic_trace14_star_coordinate {L : ℝ} {marks : Finset ℂ} (hL : 0 < L)
    (small : ∀ p ∈ marks, ‖p‖ ≤ Real.exp (-L))
    (word : Word) (mag : (wordMatrix word).trace.natAbs = 14) (f : ℂ → ℂ)
    (an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (complete : ∀ z ∈ Metric.ball (0:ℂ) 1, f z = 0 ∨ f z = 1 → z ∈ marks)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0,u) = wordLoop y hy word u)
    (finish : ∀ u, H (1,u) = imageLoop hL (pullback small f an complete)
      (pullback_shift small f an complete) u)
    (closed : ∀ s, H (s,0) = H (s,1)) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (star L marks) ∧
      (∀ z ∈ star L marks, |(φ z).re| < Real.pi^2/(2*Real.arcosh 7)) ∧
      ∀ z ∈ star L marks, φ (z+turn) = φ z + turn := by
  obtain ⟨lift, factor, deck⟩ := exists_upper_lift_of_free_star_marking hL
    (pullback small f an complete) (pullback_shift small f an complete)
    word y hy H start finish closed
  let tau := ambientLift lift
  have tauUpper (z : ℂ) (hz : z ∈ star L marks) : 0 < (tau z).im := by
    rw [show tau z = (lift ⟨z,hz⟩ : ℂ) from ambientLift_eq lift hz]
    exact (lift ⟨z,hz⟩).im_pos
  have tauCont : ContinuousOn tau (star L marks) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (UpperHalfPlane.continuous_coe.comp lift.continuous).congr fun z =>
      (ambientLift_eq lift z.2).symm
  have tauAnalytic : AnalyticOnNhd ℂ tau (star L marks) := by
    intro z hz
    apply analyticAt_of_continuous_lambda_lift (f := f ∘ coordinate L) (tauUpper z hz)
    · exact tauCont.continuousAt ((star_open L marks).mem_nhds hz)
    · exact (an _ (coordinate_mapsTo L marks small hz).1).comp (coordinate_analyticAt L z)
    · filter_upwards [(star_open L marks).mem_nhds hz] with w hw
      change thetaLambda (tau w) = f (coordinate L w)
      rw [show tau w = (lift ⟨w,hw⟩ : ℂ) from ambientLift_eq lift hw]
      exact congrArg Subtype.val (congrFun factor ⟨w,hw⟩)
  have hyperbolic : 2 < (wordSL word : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs := by
    rw [wordSL_coe, mag]
    norm_num
  obtain ⟨normal, normalAn, normalBounds, normalTurn⟩ :=
    BEAnnulus.int_deck_has_strip_coordinate (wordSL word) hyperbolic
  let φ := normal ∘ tau
  refine ⟨φ, fun z hz => (normalAn (tau z) (tauUpper z hz)).comp (tauAnalytic z hz), ?_, ?_⟩
  · intro z hz
    simpa [φ, wordSL_coe, mag, show (14 : ℝ)/2 = 7 by norm_num] using
      normalBounds (⟨tau z,tauUpper z hz⟩ : ℍ)
  · intro z hz
    have hz' : z + turn ∈ star L marks := turn_mem hz
    have hA : tau z = (lift ⟨z,hz⟩ : ℂ) := ambientLift_eq lift hz
    have hB : tau (z+turn) = (lift (shift ⟨z,hz⟩) : ℂ) := ambientLift_eq lift hz'
    have he : (lift (shift ⟨z,hz⟩) : ℂ) = ((wordSL word • lift ⟨z,hz⟩ : ℍ) : ℂ) :=
      congrArg ((↑) : ℍ → ℂ) (congrFun deck ⟨z,hz⟩)
    change normal (tau (z+turn)) = normal (tau z) + turn
    rw [hA, hB, he, turn_eq_legacy]
    simpa [StripDeckPeriod.verticalStep, StripFourier.period] using normalTurn (lift ⟨z,hz⟩)

end

end KiwiLean.R400.RadialStarLift
