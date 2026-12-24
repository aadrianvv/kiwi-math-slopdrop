import KiwiLean.R403AreaBalance

/-!
# R403: lifting fibre identities to the Hilbert space of sections

These lemmas enable the §3 exchange to be made globally. No joint
measurability of a field of polar factors is needed.
-/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

abbrev Sections (L H : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] [NormedAddCommGroup H] :=
  Lp H 2 (volume : Measure L)

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise action, allowing different domain and codomain fibres. -/
def Acts (T : Sections L F →L[ℂ] Sections L H) (W : L → F →L[ℂ] H) : Prop :=
  ∀ f : Sections L F, ∀ᵐ s, T f s = W s (f s)

namespace Acts

variable {W : L → F →L[ℂ] H} {T : Sections L F →L[ℂ] Sections L H}

theorem lift {c : ℝ} (hm : ∀ f : Sections L F, AEStronglyMeasurable (fun s ↦ W s (f s)))
    (hb : ∀ᵐ s, ∀ x, ‖W s x‖ ≤ c * ‖x‖) :
    ∃ T : Sections L F →L[ℂ] Sections L H, Acts T W := by
  let g (f : Sections L F) (s : L) := W s (f s)
  have hg (f : Sections L F) : MemLp (g f) 2 :=
    (Lp.memLp f).of_le_mul (c := c) (hm f) (hb.mono fun s h ↦ h (f s))
  let t (f : Sections L F) := (hg f).toLp (g f)
  have ht (f : Sections L F) : ∀ᵐ s, t f s = W s (f s) := (hg f).coeFn_toLp
  let A : Sections L F →ₗ[ℂ] Sections L H :=
    { toFun := t
      map_add' := by
        intro f k
        apply Lp.ext
        filter_upwards [ht (f + k), ht f, ht k, Lp.coeFn_add f k,
          Lp.coeFn_add (t f) (t k)] with s h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, map_add]
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards [ht (z • f), ht f, Lp.coeFn_smul z f, Lp.coeFn_smul z (t f)]
          with s h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, h₁, h₂, h₃, h₄, Pi.smul_apply, map_smul] }
  have hA (f : Sections L F) : ‖A f‖ ≤ c * ‖f‖ := by
    change ‖t f‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht f, hb] with s h₁ h₂
    rw [h₁]
    exact h₂ _
  exact ⟨A.mkContinuous c hA, ht⟩

theorem const (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] (J : F →L[ℂ] H) :
    ∃ B : Sections L F →L[ℂ] Sections L H, Acts B (fun _ ↦ J) :=
  lift (c := ‖J‖) (fun f ↦ J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun _ x ↦ J.le_opNorm x)

variable [CompleteSpace F] [CompleteSpace H]

lemma adjoint_of_const {J : F →L[ℂ] H} (h : Acts T (fun _ ↦ J)) :
    Acts (ContinuousLinearMap.adjoint T) (fun _ ↦ ContinuousLinearMap.adjoint J) := by
  obtain ⟨B, hB⟩ := const L (ContinuousLinearMap.adjoint J)
  have he : ContinuousLinearMap.adjoint T = B := by
    ext1 f
    apply ext_inner_left ℂ
    intro k
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h k, hB f] with s h₁ h₂
    simp only [h₁, h₂, ContinuousLinearMap.adjoint_inner_right]
  exact he.symm ▸ hB

end Acts

def Scalar (X : Sections L H →L[ℂ] Sections L H) (φ : 𝓢(L, ℂ)) : Prop :=
  ∀ f : Sections L H, ∀ᵐ s, X f s = φ s • f s

theorem scalar_exists (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ : 𝓢(L, ℂ)) :
    ∃ X : Sections L H →L[ℂ] Sections L H, Scalar X φ := by
  let W (s : L) := φ s • (1 : H →L[ℂ] H)
  have hm (f : Sections L H) : AEStronglyMeasurable (fun s ↦ W s (f s)) :=
    φ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hb : ∀ᵐ s, ∀ x, ‖W s x‖ ≤ (SchwartzMap.seminorm ℂ 0 0) φ * ‖x‖ := by
    refine Eventually.of_forall fun s x ↦ ?_
    change ‖φ s • x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℂ s) (norm_nonneg _)
  exact Acts.lift hm hb

namespace Acts

variable {T : Sections L H →L[ℂ] Sections L H} {W : L → H →L[ℂ] H}

lemma commute_scalar (h : Acts T W) {X : Sections L H →L[ℂ] Sections L H}
    {φ : 𝓢(L, ℂ)} (hx : Scalar X φ) : Commute X T := by
  apply ContinuousLinearMap.ext
  intro f
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply Lp.ext
  filter_upwards [hx (T f), h f, h (X f), hx f] with s h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, map_smul]

lemma orthogonal {Y : Sections L H →L[ℂ] Sections L H} {B : L → H →L[ℂ] H}
    (h : Acts T W) (hy : Acts Y B) (ho : ∀ s, W s * B s = 0) :
    T * Y = 0 := by
  ext1 f
  rw [mul_apply_eq_comp, zero_apply]
  apply Lp.ext
  filter_upwards [h (Y f), hy f, Lp.coeFn_zero H 2 (volume : Measure L)] with s h₁ h₂ h₃
  simp only [h₁, h₂, h₃, Pi.zero_apply]
  rw [← mul_apply_eq_comp, ho, zero_apply]

lemma bound {M A : Sections L H →L[ℂ] Sections L H} {m a : L → H →L[ℂ] H}
    (h : Acts T W) (ha : Acts A a) (hm : Acts M m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hb : ∀ᵐ s, ‖W s + a s - m s‖ ≤ γ) :
    ‖T + A - M‖ ≤ γ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hγ
  intro f
  rw [sub_apply, add_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (T f + A f) (M f), Lp.coeFn_add (T f) (A f),
    h f, ha f, hm f, hb] with s h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.sub_apply, Pi.add_apply]
  exact ((W s + a s - m s).le_opNorm (f s)).trans
    (mul_le_mul_of_nonneg_right h₆ (norm_nonneg _))

variable [CompleteSpace H]

lemma projection (h : Acts T W) (hp : ∀ s, IsStarProjection (W s)) : IsStarProjection T := by
  constructor
  · show T * T = T
    ext1 f
    rw [mul_apply_eq_comp]
    apply Lp.ext
    filter_upwards [h (T f), h f] with s h₁ h₂
    rw [h₁, h₂, ← mul_apply_eq_comp, (hp s).isIdempotentElem.eq]
  · show star T = T
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext1 f
    apply ext_inner_left ℂ
    intro k
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h k, h f] with s h₁ h₂
    simp only [h₁, h₂, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (hp s).isSelfAdjoint.star_eq]

#print axioms lift
#print axioms projection
end Acts
end KiwiLean.R403.Trace
