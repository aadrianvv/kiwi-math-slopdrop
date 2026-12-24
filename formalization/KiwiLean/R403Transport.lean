import KiwiLean.R403RealHalfspace

/-!
# R403 Part II §3: transport and stationary integrals

The middle operator is a strong integral of left multipliers times
translations. We do not use operator-norm continuity of the translations,
only continuity on individual vectors.
-/
open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Cotlar
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U : E → H →L[ℂ] H} {V : E → F →L[ℂ] F}

structure Transport (C : ColumnSystem F H) (U : E → H →L[ℂ] H) (V : E → F →L[ℂ] F) : Prop where
  outer : Motion U
  base : Motion V
  move : ∀ {A a}, C.pair A a → ∀ (y : E) (z : ℂ), C.pair ((z • U y) ∘L A ∘L V (-y)) (z • U y a)

namespace Transport
variable (h : Transport C U V)
include h

theorem line (v : E) (c : ℝ) :
    Coaction C (fun t : ℝ ↦ tone c t • U (t • v)) (fun t : ℝ ↦ V (t • v)) := by
  refine ⟨h.outer.modulated v c,h.base.direction v,?_⟩
  intro A a ha t
  rw [neg_smul]
  exact h.move ha (t • v) (tone c t)

theorem translated (v : E) :
    Coaction C (fun t : ℝ ↦ U (t • v)) (fun t : ℝ ↦ V (t • v)) := by
  refine ⟨h.outer.direction v,h.base.direction v,?_⟩
  intro A a ha t
  rw [neg_smul]
  simpa only [one_smul] using h.move ha (t • v) 1

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {B : E → H →L[ℂ] H} {k : E → ℂ} {b : E → ℝ}

omit [InnerProductSpace ℝ E] in
lemma field_integrable (hb : Integrable b μ)
    (hn : ∀ y, ‖B y‖ ≤ b y)
    (hk : Continuous k) (hk' : ∀ y, ‖k y‖ = 1)
    (hB : Continuous B) {A : F →L[ℂ] H} (f : F) :
    Integrable (fun y ↦ k y • B y (U y (A (V (-y) f)))) μ := by
  have hh : Continuous (fun y ↦ U y (A (V (-y) f))) :=
    h.outer.joint.comp (continuous_id.prodMk
      (A.continuous.comp ((h.base.cont f).comp continuous_neg)))
  refine ((hb.mul_const ‖A‖).mul_const ‖f‖).mono'
    (hk.smul (hB.clm_apply hh)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [norm_smul,hk',one_mul]
  have ha := A.le_opNorm (V (-y) f)
  rw [h.base.norm] at ha
  have hu := (B y).le_of_opNorm_le (hn y) (U y (A (V (-y) f)))
  rw [h.outer.norm] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left ha ((norm_nonneg _).trans (hn y)))

omit [InnerProductSpace ℝ E] in
theorem integral_pair (av : C.IntegratesAt μ) (hb : Integrable b μ)
    (hm : ∀ y, B y ∈ C.alg) (hn : ∀ y, ‖B y‖ ≤ b y)
    (hk : Continuous k) (hk' : ∀ y, ‖k y‖ = 1)
    (hB : Continuous B) {A : F →L[ℂ] H} {a : H} (ha : C.pair A a) :
    ∃ Z, C.pair Z (∫ y, k y • B y (U y a) ∂μ) := by
  let W := fun y ↦ B y ∘L U y ∘L A ∘L V (-y)
  have he (y) : C.pair (W y) (B y (U y a)) := by
    have hh := h.move ha y 1
    rw [one_smul,one_smul] at hh
    exact C.left (hm y) hh
  refine av he (hb.mul_const ‖A‖) ?_ (fun f ↦ h.field_integrable hb hn hk hk' hB f) ?_
  · intro y f
    simp only [W, ContinuousLinearMap.comp_apply, norm_smul,hk',one_mul]
    have hu := (B y).le_of_opNorm_le (hn y) (U y (A (V (-y) f)))
    rw [h.outer.norm] at hu
    have ha' := A.le_opNorm (V (-y) f)
    rw [h.base.norm] at ha'
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left ha' ((norm_nonneg _).trans (hn y)))
  · refine (hb.mul_const ‖a‖).mono' (hk.smul (hB.clm_apply (h.outer.cont a))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y ↦ by
      rw [norm_smul,hk',one_mul]
      simpa only [h.outer.norm] using (B y).le_of_opNorm_le (hn y) (U y a)

theorem integral_stable (s : C.Seeds) (av : C.IntegratesAt μ)
    (hb : Integrable b μ) (hm : ∀ y, B y ∈ C.alg) (hn : ∀ y, ‖B y‖ ≤ b y)
    (hk : Continuous k) (hk' : ∀ y, ‖k y‖ = 1)
    (hB : Continuous B) {M : H →L[ℂ] H}
    (hM : ∀ a, M a = ∫ y, k y • B y (U y a) ∂μ) :
    C.Propagates M (∫ y, b y ∂μ) := by
  refine ⟨integral_nonneg (fun y ↦ (norm_nonneg _).trans (hn y)),?_⟩
  intro ι _ r
  choose Z hz using fun i ↦ h.integral_pair av hb hm hn hk hk' hB (r.pair i)
  let p : C.Row ι := ⟨Z,M ∘ r.a,fun i ↦ by rw [Function.comp_apply,hM]; exact hz i⟩
  let q (y : E) := ((h.translated y).translated r 1).left (hm y)
  have eq (y : E) (i : ι) : (q y).a i = B y (U y (r.a i)) := by
    change B y (U ((1:ℝ) • y) (r.a i)) = _
    rw [one_smul]
  apply p.bound.mono
  rw [← integral_mul_const]
  apply p.cost_integral s q (k := k) _ _ (hb.mul_const _)
  · intro y
    rw [hk',one_mul]
    have hh := ((h.translated y).translated r 1).cost_left s (hm y)
    rw [(h.translated y).cost_translated] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hn y) r.cost_nonneg)
  · intro i
    simp_rw [eq]
    exact hM _
  · intro i
    simp_rw [eq]
    refine (hb.mul_const ‖r.a i‖).mono'
      (hk.smul (hB.clm_apply (h.outer.cont _))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y ↦ by
      rw [norm_smul,hk',one_mul]
      simpa only [h.outer.norm] using (B y).le_of_opNorm_le (hn y) (U y (r.a i))

#print axioms integral_stable
end Transport
end KiwiLean.R403.Cotlar
