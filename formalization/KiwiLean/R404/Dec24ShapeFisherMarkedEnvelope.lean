import KiwiLean.R404.TriangularFisherActualEnvelope
import KiwiLean.R404.TriangularTerminalAttachment
import KiwiLean.R404.TriangularTerminalPhase

import KiwiLean.R404.Dec24ShapeTerminalEnergy
import KiwiLean.R404.Dec24ShapeEnergyCharge
import KiwiLean.R404.Dec24ActualTerminalFisher

/-! The marked Fisher envelope on the literal terminal shell at *any* base scale, for a completely arbitrary finite deterministic spatial polynomial. Its only observable-dependent factor is the true L² energy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem exists_actual_terminal_marked_envelope (m : ℕ) {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ (I : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (θ : ℝ), θ ∈ Icc (-π) π →
        let r := ((4*s : ℕ):ℝ)
        ‖markedCF p r I w θ‖ ≤ markedEnergy p r I w *
          (E*Real.sqrt (r^(-armExponent))*Real.exp (-(γ*r)*|θ|^(1/volumeExponent))) := by
  obtain ⟨α,hα,hαπ,hαhi,hαlo⟩ := exists_fisher_alpha hK hk
  obtain ⟨κ,hκ,hPhase⟩ := exists_uniform_grid_wired_phase_gap hK hk hShield hε hα ht₀ hαπ hαhi hαlo
  let T := fisherWidthCeiling α t₀
  let s₀ := 1920*T
  let η := (c₁*c₂*c₃/2)/s₀
  let c := (attachmentRate*(c₁*c₂*c₃))/s₀
  let A := K*(20 : ℝ)^armExponent
  let Cbad := 4*A*c₀⁻¹
  let γ := reservoirRate κ η c
  let Ef := Real.sqrt Cbad + Real.sqrt K*Real.exp (κ*(m:ℝ))
  let Es := Real.sqrt K*Real.exp ((γ/2)*s₀)
  let E := max Ef Es
  have hT : 0 < T := fisherWidthCeiling_pos hα t₀
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by have h := attachmentRate_pos; dsimp [c]; positivity
  have hCbad : 0 ≤ Cbad := by unfold Cbad A; positivity
  have gp := reservoirRate_pos hκ hη hc
  have enon : 0≤E := (show 0≤Ef by dsimp [Ef]; positivity).trans (le_max_left _ _)
  refine ⟨E,enon,γ/2,half_pos gp,?_⟩
  intro s hs hSides p hp hp' H I w θ hθI
  let R : ℕ := 4*s
  let r : ℝ := R
  let u := fisherFrequencyUnit θ
  let L := r*u
  have hR : 0 < R := by dsimp [R]; omega
  have hr : 0 < r := by change (0 : ℝ) < (R : ℝ); exact_mod_cast hR
  have hL : 0 ≤ L := mul_nonneg hr.le (fisherFrequencyUnit_nonneg θ)
  have hπ : |θ| ≤ π := abs_le.mpr hθI
  have hMass := terminalShell_mass_le_of_originArm (H.arm_upper R hR le_rfl)
  let en := markedEnergy p r I w
  have en0 : 0≤en := Real.sqrt_nonneg _
  have ge : -((γ/2)*r)*|θ|^(1/volumeExponent) = -((γ/2)*L) := by unfold L u fisherFrequencyUnit; ring
  change ‖markedCF p r I w θ‖ ≤ en*(E*Real.sqrt (r^(-armExponent))*Real.exp (-((γ/2)*r)*|θ|^(1/volumeExponent)))
  rw [ge]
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
    have gap (i : X.TerminalCode) (z : Fin (X.size i.1)) (_hz : z ∈ i.2.1) :
        ‖∫ bits, latticePhase θ ((X.terminalLayout i).wiredMass z bits)
          ∂(X.terminalLayout i).interiorLaw z p‖ ≤ Real.exp (-κ) := by
      have hh := hPhase hNonzero hπ hR p hp hp' (H.shield t ht₀' hlarge)
        (fun v hv hvt => H.arm_upper v hv (by omega))
        (H.arm_lower (3*t) (by omega) (by omega)) i.1 z
      change ‖∫ n, latticePhase θ n ∂Measure.map ((X.terminalLayout i).wiredMass z) ((X.terminalLayout i).interiorLaw z p)‖ ≤ Real.exp (-κ) at hh
      rw [integral_map
        ((X.terminalLayout i).measurable_wiredMass (X.finite_interior i.1 z)).aemeasurable
        (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at hh
      exact hh
    have hBound := X.terminal_marked_energy hR p I w θ (η*L) hκ.le gap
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
    have priced := Shape.sqrt_reservoir_charge m hCbad hK (Real.rpow_nonneg hr.le (-armExponent)) hL
      gp.le (min_le_right c (κ*η)) hBad hMass
    exact hBound.trans (mul_le_mul_of_nonneg_left (priced.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ef Es) (Real.sqrt_nonneg _))
        (Real.exp_pos _).le)) en0)
  · have sm : L≤s₀ := le_of_not_gt hBig
    have pb := Real.sqrt_le_sqrt hMass
    rw [Real.sqrt_mul hK] at pb
    have e : Real.sqrt K ≤ Es*Real.exp (-((γ/2)*L)) := by
      have ex : 1 ≤ Real.exp ((γ/2)*s₀-((γ/2)*L)) :=
        Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ γ / 2)))
      calc
        _ = Real.sqrt K*1 := (mul_one _).symm
        _ ≤ Real.sqrt K*Real.exp ((γ/2)*s₀-((γ/2)*L)) := mul_le_mul_of_nonneg_left ex (Real.sqrt_nonneg _)
        _ = _ := by dsimp only [Es]; rw [sub_eq_add_neg,Real.exp_add]; ring
    apply (markedCF_norm_small p r I w θ).trans
    apply mul_le_mul_of_nonneg_left _ en0
    apply pb.trans
    calc
      _ ≤ (E*Real.exp (-((γ/2)*L)))*Real.sqrt (r^(-armExponent)) :=
        mul_le_mul_of_nonneg_right (e.trans
          (mul_le_mul_of_nonneg_right (le_max_right Ef Es) (Real.exp_pos _).le)) (Real.sqrt_nonneg _)
      _ = _ := by ring

#print axioms exists_actual_terminal_marked_envelope
end KiwiLean.R404.Triangular
end
