import KiwiLean.R404.Dec23TerminalIntegral
import KiwiLean.R404.TriangularTerminalAttachment
import KiwiLean.R404.TriangularTerminalPhase
import KiwiLean.R404.TriangularFisherActualEnvelope
/-! The last dyadic spatial shell, on the actual triangular Bernoulli law.
No diameter cutoff on the exterior and no Fourier, phase, attachment, or local
limit hypothesis. The same ordinary finite-scale crossing/arm estimates used
for bounded shells suffice for this genuinely infinite-exterior branch. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem finiteTerminal_mass_le_of_originArm {s : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {K : ℝ} (h : (siteLaw p).real {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent)) :
    (siteLaw p).real (finiteShell (terminalShell clusterRadius ((4*s : ℕ) : ℝ)) clusterVolume) ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent) := by
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨hω,_⟩
  simpa only [mem_ofPred_eq,ENNReal.ofReal_natCast] using hω.1

theorem exists_actual_terminal_fourier {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ShellFourierEnvelope (lastShellMass p ((4*s : ℕ) : ℝ))
        (E * ((4*s : ℕ) : ℝ)^(-armExponent)) γ ((4*s : ℕ) : ℝ) volumeExponent := by
  obtain ⟨α,hα,hαπ,hαhi,hαlo⟩ := exists_fisher_alpha hK hk
  obtain ⟨κ,hκ,hPhase⟩ := exists_uniform_grid_wired_phase_gap hK hk hShield hε hα ht₀ hαπ hαhi hαlo
  let T := fisherWidthCeiling α t₀
  let s₀ := 1920*T
  let η := (c₁*c₂*c₃/2)/s₀
  let c := (attachmentRate*(c₁*c₂*c₃))/s₀
  let A := K*(20 : ℝ)^armExponent
  let Cbad := 4*A*c₀⁻¹
  let γ := reservoirRate κ η c
  let E := reservoirPrefactor κ η c s₀ K Cbad
  have hT : 0 < T := fisherWidthCeiling_pos hα t₀
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by have h := attachmentRate_pos; dsimp [c]; positivity
  have hCbad : 0 ≤ Cbad := by unfold Cbad A; positivity
  refine ⟨E,reservoirPrefactor_nonneg hK hCbad,γ,reservoirRate_pos hκ hη hc,?_⟩
  intro s hs hSides p hp hp' H θ hθI
  let R : ℕ := 4*s
  let r : ℝ := R
  let u := fisherFrequencyUnit θ
  let L := r*u
  have hR : 0 < R := by dsimp [R]; omega
  have hr : 0 < r := by change (0 : ℝ) < (R : ℝ); exact_mod_cast hR
  have hL : 0 ≤ L := mul_nonneg hr.le (fisherFrequencyUnit_nonneg θ)
  have hπ : |θ| ≤ π := abs_le.mpr hθI
  have hMass := finiteTerminal_mass_le_of_originArm (H.arm_upper R hR le_rfl)
  have hExp : -(γ*r) * |θ|^(1/volumeExponent) = -(γ*L) := by
    unfold L u fisherFrequencyUnit
    ring
  change _ ≤ (E * r^(-armExponent)) * Real.exp (-(γ*r) * |θ|^(1/volumeExponent))
  rw [hExp]
  have hSmallBound : ‖shellCharacteristic (lastShellMass p r) θ‖ ≤ K * r^(-armExponent) :=
    (norm_measuredShellCharacteristic_le_mass (terminalShell_measurable measurable_clusterRadius r)
      measurable_clusterVolume θ).trans hMass
  by_cases hBig : s₀ < L
  · have hNonzero : θ ≠ 0 := by
      intro h
      have hzero : u = 0 := by rw [show u = |θ|^(1/volumeExponent) from rfl,h,abs_zero,
        Real.zero_rpow (by positivity [volumeExponent_pos] : (1 / volumeExponent) ≠ 0)]
      have : L = 0 := by simp [L,hzero]
      linarith
    let t := fisherWidth α t₀ θ
    have ht₀' : t₀ ≤ t := fisherWidth_ge_base hNonzero hα (by omega)
    have ht : 20 ≤ t := ht₀.trans ht₀'
    have htPos : 0 < t := by omega
    let _ : Fact (0 < t) := ⟨htPos⟩
    have hlarge : 480*t ≤ s := enough_columns_of_large_frequencyScale hNonzero hα hπ
      (by simpa only [L,u,r,R,Nat.cast_mul,Nat.cast_ofNat,s₀,T] using hBig)
    let cols := spacedStripColumns htPos hlarge
    let henv (b : GridBox R t) : AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t :=
      AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary hFace
    let X := gridExploration hR henv
    let P := X.terminalPartition hR p
    have hPhase' := hPhase hNonzero hπ hR p hp hp' (H.shield t ht₀' hlarge)
      (fun z hz hzt => H.arm_upper z hz (by omega))
      (H.arm_lower (3*t) (by omega) (by omega))
    have hBound:=X.terminal_characteristic_le_wired hR p θ (η*L) hκ.le hPhase'
    have hArm : (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) ≤
        A * (4*(s : ℝ))^(-armExponent) := by
      simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using innerArm_mass_le_of_originArm ht hlarge hK H.arm_upper
    have hBad₀ := measureReal_terminal_grid_badEvent_le_FISHER4 hs ht hlarge cols hSides p H.bk hc₀ hc₀₁
      H.blocker h₁.le h₂.le h₃.le hArm henv (H.strip t htPos ht₀' hlarge)
    have hWide : L/s₀ ≤ attachmentScale s t := by
      have hWidth := fisherWidth_mul_unit_le_ceiling (t₀ := t₀) hNonzero hα hπ
      have ht' : 0 < (t : ℝ) := by exact_mod_cast htPos
      have hT' : 0 < 1920*(t : ℝ) := by positivity
      unfold attachmentScale
      rw [le_div_iff₀ hT']
      have hLeft : L / s₀ * (1920*(t : ℝ)) = r * ((t : ℝ)*u) / T := by
        unfold L s₀
        field_simp
      rw [hLeft,div_le_iff₀ hT]
      have hW : (t : ℝ)*u ≤ T := hWidth
      have h := mul_le_mul_of_nonneg_left hW hr.le
      simpa only [r,R,Nat.cast_mul,Nat.cast_ofNat] using h
    have hCut : η*L ≤ (c₁*c₂*c₃/2)*attachmentScale s t := by
      have he : η*L = (c₁*c₂*c₃/2)*(L/s₀) := by unfold η; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (by positivity)
    have hRate : c*L ≤ attachmentRate*(c₁*c₂*c₃)*attachmentScale s t := by
      have he : c*L = (attachmentRate*(c₁*c₂*c₃))*(L/s₀) := by unfold c; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (mul_nonneg attachmentRate_pos.le (by positivity))
    have hBad : (siteLaw p).real (P.badEvent (η*L)) ≤ Cbad * r^(-armExponent) * Real.exp (-(γ*L)) := by
      refine ((measureReal_mono ?_).trans hBad₀).trans ?_
      · intro ω hw
        obtain ⟨i,hi⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨i.val,i.property.trans_le hCut⟩,hi⟩
      · have heR : 4*(s : ℝ) = r := by simp [r,R]
        rw [heR]
        change Cbad * r^(-armExponent) * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t)) ≤ _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_left c (κ*η)) hL).trans hRate)
    have hGood : (siteLaw p).real (finiteShell (terminalShell clusterRadius r) clusterVolume) *
          Real.exp (-(κ*(η*L))) ≤ K * r^(-armExponent) * Real.exp (-(γ*L)) := by
      apply mul_le_mul hMass _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c (κ*η)) hL)
    refine hBound.trans ((add_le_add hBad hGood).trans ?_)
    calc
      _ = ((K+Cbad)*r^(-armExponent))*Real.exp (-(γ*L)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hSmall : L ≤ s₀ := le_of_not_gt hBig
    refine hSmallBound.trans ?_
    have hγ : 0 < γ := reservoirRate_pos hκ hη hc
    have hFactor : Real.exp (γ*L) * Real.exp (-(γ*L)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = ((K * Real.exp (γ*L))*r^(-armExponent))*Real.exp (-(γ*L)) := by
        calc
          _ = (K * r^(-armExponent)) * (Real.exp (γ*L) * Real.exp (-(γ*L))) := by rw [hFactor,mul_one]
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans _ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSmall hγ.le)) hK

/-- The literal untruncated finite-volume law on the last shell has the required
unit-lattice factor for every difference order, independent of the exterior mass. -/
theorem exists_actual_terminal_local_bound {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) (j:ℕ) :
    ∃ B ≥ 0, ∀ {s:ℕ}, 0<s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0:ℝ) 1, ε ≤ (p:ℝ) → ε ≤ 1-(p:ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ n:ℕ, let r:ℝ:=(4*s:ℕ); |diff j (lastShellMass p r) n| ≤ B*r^(-(armExponent+volumeExponent*(1+(j:ℝ)))) := by
  obtain ⟨E,hE,γ,hγ,env⟩:=exists_actual_terminal_fourier ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  let B:=fourierConstant volumeExponent γ j*E
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro s hs sides p plo phi H n r
  have hr:0<r:=by change (0:ℝ)<((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have he:=env hs sides p plo phi H
  have ht:=terminalShell_measurable measurable_clusterRadius r
  have sum:Summable (fun l=>|lastShellMass p r l|):=by
    have nonneg (i:ℕ):0≤lastShellMass p r i:=measuredShellMass_nonneg _ _ _ _
    simpa only [abs_of_nonneg (nonneg _)] using (show Summable (lastShellMass p r) from measuredShellMass_summable ht measurable_clusterVolume)
  have b:=diff_le_of_shellFourier sum (mul_nonneg hE (by positivity)) hγ hr volumeExponent_pos he j n
  have powid: -armExponent-volumeExponent*((j+1:ℕ):ℝ)= -(armExponent+volumeExponent*(1+(j:ℝ))):=by push_cast; ring
  rw [←mul_assoc,mul_div_assoc,←Real.rpow_natCast (r^volumeExponent),←Real.rpow_mul hr.le,←Real.rpow_sub hr,powid] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms exists_actual_terminal_fourier
#print axioms exists_actual_terminal_local_bound
end KiwiLean.R404.Triangular
