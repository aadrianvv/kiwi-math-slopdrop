import KiwiLean.R404.TriangularGPSLiteralTimeNormalization
import KiwiLean.R404.TriangularShortcutQuadStateLaw

/-! R404 PROOF §2: exact input audit for the GPS quad law. Published
weak convergence in its own time parameter and the Skorokhod
representation may be supplied purely on the quad states. The
microscopic decoding and the factor `2 c₄ λ` are proved here. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

universe u

def gpsPhysicalTime (fourArm : ℝ → ℝ) (p : ℝ → Set.Icc (0 : ℝ) 1) (R : ℝ) : ℝ :=
  let v := (p R : ℝ)-1/2;
  (-gpsParameterSign v * Real.log (1-2*|v|)) / gpsFourArmClock fourArm R

theorem gpsParameterSign_mul_pos (x : ℝ) {y : ℝ} (hy : 0 < y) :
    gpsParameterSign (x*y) = gpsParameterSign x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [gpsParameterSign,ite_eq_left (mul_neg_of_neg_of_pos h hy),gpsParameterSign,ite_eq_left h]
  · subst x
    rw [zero_mul]
  · have H := mul_pos h hy
    rw [gpsParameterSign,ite_eq_right H.not_gt,ite_eq_right H.ne',gpsParameterSign,ite_eq_right h.not_gt,ite_eq_right h.ne']

theorem NearCriticalMultipointPath.gpsPhysicalTime_eventually_eq_literal {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam)
    (fourArm : ℝ → ℝ) :
    gpsPhysicalTime fourArm f.p =ᶠ[atTop] gpsLiteralTime fourArm f.parameter := by
  filter_upwards [f.parameter_eq,eventually_gt_atTop (0 : ℝ)] with R h Rpos
  have H := Real.rpow_pos_of_pos Rpos (-(3/4:ℝ))
  have hOffset : (f.p R : ℝ)-1/2 = f.parameter R * R^(-(3/4:ℝ)) := by rw [h]; ring
  change -gpsParameterSign ((f.p R : ℝ)-1/2)*Real.log (1-2*|(f.p R : ℝ)-1/2|)/gpsFourArmClock fourArm R = _
  rw [hOffset,gpsParameterSign_mul_pos _ H,abs_mul,abs_of_pos H,gpsLiteralTime,← mul_assoc]

theorem NearCriticalMultipointPath.tendsto_gpsPhysicalTime {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam c : ℝ} (f : NearCriticalMultipointPath z o lam)
    {fourArm : ℝ → ℝ} (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c)) :
    Tendsto (gpsPhysicalTime fourArm f.p) atTop (𝓝 (2*c*lam)) :=
  (f.tendsto_gpsLiteralTime hFour).congr' (f.gpsPhysicalTime_eventually_eq_literal fourArm).symm

theorem NearCriticalMultipointPath.eventually_probability_interior {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) :
    ∀ᶠ R in atTop, (f.p R : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hMesh : Tendsto (fun R : ℝ => R^(-(3/4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hSmall : Tendsto (fun R => f.parameter R * R^(-(3/4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using f.parameter_limit.mul hMesh
  filter_upwards [f.parameter_eq,hSmall (Ioo_mem_nhds (show -(1/2 : ℝ) < 0 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num))] with R h hPos
  change f.parameter R * R^(-(3/4 : ℝ)) ∈ Ioo (-(1/2 : ℝ)) (1/2) at hPos
  rw [h]
  exact ⟨by linarith only [hPos.1],by linarith only [hPos.2]⟩

/-- External GPS state convergence in its own clock, expressed after
Skorokhod representation on arbitrary diverging sequences. There are
no discrete connection tests or cluster events in this input. -/
def GPSStateLimitInput {State : Type u} [TopologicalSpace State] [MeasurableSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutQuadStateEncoding D)
    (law : ℝ → Measure State) (fourArm : ℝ → ℝ) : Prop :=
  ∀ (p : ℝ → Set.Icc (0 : ℝ) 1) (t : ℝ),
    (∀ᶠ R in atTop, (p R : ℝ) ∈ Ioo (0 : ℝ) 1) →
    Tendsto (gpsPhysicalTime fourArm p) atTop (𝓝 t) →
    ShortcutQuadCofinalStateCouplings E (law t) p

theorem ShortcutMacroQuadInputs.of_gpsStateLimit {ι σ : Type*} {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State] [MeasurableEq State]
    {D : ShortcutQuadTopology State} (E : ShortcutQuadStateEncoding D)
    (law : ℝ → Measure State) (fourArm : ℝ → ℝ)
    (gps : GPSStateLimitInput E law fourArm) {z : ι → PhysicalPlane} {o : ι} {lam c : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c))
    (straighten : ShortcutArcStraightening PhysicalPlane)
    (ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p q C β)
    (armLower : ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)) :
    ShortcutMacroQuadInputs D (law (2*c*lam)) f :=
  ⟨straighten,ordinary,fun j => (gps (f j).p _ (f j).eventually_probability_interior
    ((f j).tendsto_gpsPhysicalTime hFour)).to_cofinal,armLower⟩

#print axioms NearCriticalMultipointPath.tendsto_gpsPhysicalTime
#print axioms ShortcutMacroQuadInputs.of_gpsStateLimit

end KiwiLean.R404.Triangular
