import KiwiLean.R400.LambdaLevelTwo
import KiwiLean.R400.LambdaCuspInjectivity

/-!
# R400: the actual modular lambda fibres are precisely the marked orbits

Only existence of a modular fundamental-domain representative and
compactness of its height truncation enter. A small nonzero target
first forces high representatives, and then only the two target
symmetries fixing the cusp at zero are possible. The genuine nome
inverse makes that entire fibre a level-two orbit. Covering-map
uniqueness transports this single-fibre statement to every fibre.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LambdaFibres

open Set Function UpperHalfPlane unitInterval
open scoped MatrixGroups Topology
open LambdaFiniteSymmetries LambdaCompactReduction ThetaLambdaCovering
open LambdaLevelTwo LambdaCuspInjectivity LambdaMarkedLoops LambdaWordMonodromy IntervalReplay
noncomputable section

private theorem sl_action_continuous (g : SL(2, ℤ)) : Continuous (fun τ : ℍ => g • τ) := by
  change Continuous (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ)
  exact continuous_const_smul _

/-- Every one of the six targets of the compact height truncation
stays uniformly away from zero. This needs no choice of unique
fundamental-domain representatives. -/
theorem truncated_lambda_target_symmetries_away_from_zero (Y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ ModularGroup.truncatedFundamentalDomain Y, ∀ i : Fin 6,
      δ ≤ ‖targetSym i (upperLambda v)‖ := by
  let F := ModularGroup.truncatedFundamentalDomain Y
  let images : Set ℂ := ⋃ i : Fin 6, (fun v : ℍ => upperLambda (representative i • v)) '' F
  have compact : IsCompact images := by
    apply isCompact_iUnion
    intro i
    refine (ModularGroup.isCompact_truncatedFundamentalDomain Y).image ?_
    exact (continuous_subtype_val.comp lambdaMap_isLocalHomeomorph.continuous).comp
      (sl_action_continuous (representative i))
  have zeroOut : (0 : ℂ) ∉ images := by
    intro h
    rcases mem_iUnion.mp h with ⟨i, v, _, zero⟩
    exact (upperLambda_punctures (representative i • v)).1 zero
  obtain ⟨δ, δPos, ballIn⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl 0 zeroOut
  refine ⟨δ, δPos, fun v inF i => ?_⟩
  rw [← representative_acts]
  have inImages : upperLambda (representative i • v) ∈ images :=
    mem_iUnion.mpr ⟨i, mem_image_of_mem _ inF⟩
  by_contra! small
  exact ballIn (by simpa only [Metric.mem_ball, dist_zero_right] using small) inImages

/-- If a point and its finite image are both close to zero, the
corresponding representative is the identity or T. -/
theorem small_lambda_symmetry_index {z : ℂ} (nonzero : z ≠ 0)
    (small : ‖z‖ < 1 / 4) {i : Fin 6} (imageSmall : ‖targetSym i z‖ < 1 / 4) :
    i = 0 ∨ i = 2 := by
  have subLower : (3 : ℝ) / 4 < ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have subUpper : ‖1 - z‖ ≤ 1 + ‖z‖ := by
    simpa only [norm_one] using norm_sub_le (1 : ℂ) z
  have zPos : 0 < ‖z‖ := norm_pos_iff.mpr nonzero
  fin_cases i
  · exact Or.inl rfl
  · exfalso
    have h : ‖1 - z‖ < 1 / 4 := imageSmall
    linarith
  · exact Or.inr rfl
  · exfalso
    change ‖(z - 1) / z‖ < 1 / 4 at imageSmall
    have h : ‖z - 1‖ / ‖z‖ < 1 / 4 := by simpa only [norm_div] using imageSmall
    have cross := (div_lt_iff₀ zPos).mp h
    rw [norm_sub_rev] at cross
    linarith
  · exfalso
    change ‖1 / (1 - z)‖ < 1 / 4 at imageSmall
    have h : 1 / ‖1 - z‖ < 1 / 4 := by simpa only [norm_div, norm_one] using imageSmall
    have cross := (div_lt_iff₀ (by linarith : 0 < ‖1 - z‖)).mp h
    linarith
  · exfalso
    change ‖1 / z‖ < 1 / 4 at imageSmall
    have h : 1 / ‖z‖ < 1 / 4 := by simpa only [norm_div, norm_one] using imageSmall
    have cross := (div_lt_iff₀ zPos).mp h
    linarith

private theorem small_representative_preserves_height {i : Fin 6} (good : i = 0 ∨ i = 2)
    (v : ℍ) : (representative i • v).im = v.im := by
  rcases good with rfl | rfl
  · change ((1 : SL(2, ℤ)) • v).im = v.im
    rw [one_smul]
  · change (ModularGroup.T • v).im = v.im
    rw [UpperHalfPlane.modular_T_smul]
    change (((1 : ℝ) +ᵥ v : ℍ) : ℂ).im = (v : ℂ).im
    rw [UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im, zero_add]

/-- Small complex lambda value guarantees an actual high representative
in the same level-two orbit, not merely in the full modular orbit. -/
theorem small_lambda_has_high_gammaTwo_representative (Y : ℝ)
    (highSmall : ∀ v : ℍ, Y ≤ v.im → ‖upperLambda v‖ < 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℍ, ‖upperLambda τ‖ < δ →
      ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma 2 ∧ Y ≤ (g • τ).im := by
  obtain ⟨δ₀, δ₀Pos, lowAvoid⟩ := truncated_lambda_target_symmetries_away_from_zero Y
  refine ⟨min δ₀ (1 / 4), lt_min δ₀Pos (by norm_num), fun τ near => ?_⟩
  obtain ⟨γ, reduced⟩ := ModularGroup.exists_smul_mem_fd τ
  let v : ℍ := γ • τ
  obtain ⟨i, residue, action⟩ := exists_levelTwo_analytic_label γ⁻¹
  have source : upperLambda τ = targetSym i (upperLambda v) := by
    simpa only [v, inv_smul_smul] using action v
  have vHigh : Y < v.im := by
    by_contra! low
    have notNear := lowAvoid v ⟨reduced, low⟩ i
    rw [← source] at notNear
    exact (not_lt_of_ge notNear) (near.trans_le (min_le_left _ _))
  have label : i = 0 ∨ i = 2 :=
    small_lambda_symmetry_index (upperLambda_punctures v).1 (highSmall v vHigh.le)
      (by rw [← source]; exact near.trans_le (min_le_right _ _))
  refine ⟨representative i * γ, ?_, ?_⟩
  · change reduction (representative i * γ) = 1
    rw [map_mul, ← residue, map_inv, inv_mul_cancel]
  · rw [mul_smul, small_representative_preserves_height label]
    exact vHigh.le

/-- A punctured neighborhood of zero has exactly one level-two orbit
in each fibre. Two high representatives with equal lambda have equal
nomes and consequently differ by an even translation. -/
theorem exists_small_fibres_transitive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ υ : ℍ, ‖upperLambda τ‖ < δ → lambdaMap τ = lambdaMap υ →
      ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma 2 ∧ g • τ = υ := by
  obtain ⟨ε, εPos, injectiveNome⟩ := exists_nome_disk_inj
  obtain ⟨Yq, qSmall⟩ := eventually_small_nome_at_height εPos
  obtain ⟨Ylambda, lambdaSmall⟩ := eventually_small_at_height (show (0 : ℝ) < 1 / 4 by norm_num)
  let Y := max Yq Ylambda
  obtain ⟨δ, δPos, high⟩ := small_lambda_has_high_gammaTwo_representative Y
    (fun v hv => lambdaSmall v ((le_max_right _ _).trans hv))
  refine ⟨δ, δPos, fun τ υ near same => ?_⟩
  have sameUpper : upperLambda τ = upperLambda υ := congrArg Subtype.val same
  obtain ⟨hτ, levelτ, highτ⟩ := high τ near
  obtain ⟨hυ, levelυ, highυ⟩ := high υ (by rwa [← sameUpper])
  let τ' : ℍ := hτ • τ
  let υ' : ℍ := hυ • υ
  have sameChosen : upperLambda τ' = upperLambda υ' := by
    exact congrArg Subtype.val ((lambdaMap_gammaTwo_invariant hτ levelτ τ).trans
      (same.trans (lambdaMap_gammaTwo_invariant hυ levelυ υ).symm))
  have τIn : exactNome (τ' : ℂ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact qSmall τ' ((le_max_left _ _).trans highτ)
  have υIn : exactNome (υ' : ℂ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact qSmall υ' ((le_max_left _ _).trans highυ)
  have nomeEqual := injectiveNome τIn υIn
    (by simpa only [upperLambda_eq_lambdaOfNome] using sameChosen)
  obtain ⟨n, translate⟩ := same_nome_even_translation υ' τ' nomeEqual.symm
  have levelTranslate : ModularGroup.T ^ (2 * n) ∈ CongruenceSubgroup.Gamma 2 :=
    CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 (2 * n) ⟨n, rfl⟩
  refine ⟨hυ⁻¹ * (ModularGroup.T ^ (2 * n) * hτ),
    (CongruenceSubgroup.Gamma 2).mul_mem ((CongruenceSubgroup.Gamma 2).inv_mem levelυ)
      ((CongruenceSubgroup.Gamma 2).mul_mem levelTranslate levelτ), ?_⟩
  rw [mul_smul, mul_smul]
  change hυ⁻¹ • (ModularGroup.T ^ (2 * n) • τ') = υ
  rw [← translate, show υ' = hυ • υ from rfl, inv_smul_smul]

/-- Exact fibre classification. Transfer the simultaneous lifts to
a small target along one path, find their common level-two orbit there,
and compare them by uniqueness on the connected parameter interval. -/
theorem lambdaMap_eq_iff_gammaTwo_action (τ υ : ℍ) :
    lambdaMap τ = lambdaMap υ ↔
      ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma 2 ∧ g • τ = υ := by
  constructor
  · intro same
    let _ : PathConnectedSpace PuncturedPlane := isPathConnected_iff_pathConnectedSpace.mp punctured_pathConnected
    obtain ⟨δ, δPos, transitive⟩ := exists_small_fibres_transitive
    let η := min (δ / 2) (1 / 2)
    have ηPos : 0 < η := lt_min (by linarith) (by norm_num)
    have ηSmall : η < δ := (min_le_left _ _).trans_lt (by linarith)
    have ηLT : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let target : PuncturedPlane := ⟨(η : ℂ), Complex.ofReal_ne_zero.mpr ηPos.ne',
      fun sameOne => ηLT.ne (by exact_mod_cast sameOne)⟩
    have targetNear : ‖(target : ℂ)‖ < δ := by
      change ‖(η : ℂ)‖ < δ
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ηPos.le] using ηSmall
    let path : Path (lambdaMap τ) target := PathConnectedSpace.somePath _ _
    let cov := lambdaMap_isCoveringMap
    let liftτ := cov.liftPath path τ path.source
    let liftυ := cov.liftPath path υ (path.source.trans same)
    have aboveτ := cov.liftPath_lifts path τ path.source
    have aboveυ := cov.liftPath_lifts path υ (path.source.trans same)
    have endτ : lambdaMap (liftτ 1) = target := (congrFun aboveτ 1).trans path.target
    have endυ : lambdaMap (liftυ 1) = target := (congrFun aboveυ 1).trans path.target
    have near : ‖upperLambda (liftτ 1)‖ < δ := by
      change ‖(lambdaMap (liftτ 1) : ℂ)‖ < δ
      rwa [endτ]
    obtain ⟨g, levelTwo, atEnd⟩ := transitive (liftτ 1) (liftυ 1) near (endτ.trans endυ.symm)
    have continuousAct : Continuous (fun u : I => g • liftτ u) :=
      (sl_action_continuous g).comp liftτ.continuous
    have sameProjection :
        lambdaMap ∘ (fun u : I => g • liftτ u) = lambdaMap ∘ liftυ := by
      funext u
      exact (lambdaMap_gammaTwo_invariant g levelTwo (liftτ u)).trans
        ((congrFun aboveτ u).trans (congrFun aboveυ u).symm)
    have equal := cov.eq_of_comp_eq continuousAct liftυ.continuous sameProjection 1 atEnd
    have atStart := congrFun equal 0
    change g • liftτ 0 = liftυ 0 at atStart
    rw [show liftτ 0 = τ from cov.liftPath_zero path τ path.source,
      show liftυ 0 = υ from cov.liftPath_zero path υ (path.source.trans same)] at atStart
    exact ⟨g, levelTwo, atStart⟩
  · rintro ⟨g, levelTwo, rfl⟩
    exact (lambdaMap_gammaTwo_invariant g levelTwo τ).symm

/-- Every actual fibre equality has a marked word action, not just
some unidentified covering transformation. -/
theorem lambdaMap_eq_iff_marked_word_action (τ υ : ℍ) :
    lambdaMap τ = lambdaMap υ ↔ ∃ word : Word, wordSL word • τ = υ := by
  constructor
  · intro equal
    obtain ⟨g, levelTwo, sends⟩ := (lambdaMap_eq_iff_gammaTwo_action τ υ).mp equal
    obtain ⟨word, action⟩ := gammaTwo_has_marked_word_action g levelTwo
    exact ⟨word, (action τ).trans sends⟩
  · rintro ⟨word, rfl⟩
    exact (lambda_wordSL word τ).symm

/-- A continuous symmetry of the actual theta covering is the actual
action of a marked word. It is enough to recognize its image of i;
connected covering uniqueness then forces the whole map. -/
theorem lambdaMap_continuous_deck_is_marked_action (D : ℍ → ℍ) (continuousD : Continuous D)
    (preserves : ∀ τ, lambdaMap (D τ) = lambdaMap τ) :
    ∃ word : Word, D = fun τ => wordSL word • τ := by
  obtain ⟨word, based⟩ :=
    (lambdaMap_eq_iff_marked_word_action baseTau (D baseTau)).mp (preserves baseTau).symm
  have sameProjection : lambdaMap ∘ D = lambdaMap ∘ fun τ => wordSL word • τ :=
    funext (fun τ => (preserves τ).trans (lambda_wordSL word τ).symm)
  exact ⟨word, lambdaMap_isCoveringMap.eq_of_comp_eq continuousD
    (sl_action_continuous (wordSL word)) sameProjection baseTau based.symm⟩

end

end KiwiLean.R400.LambdaFibres
