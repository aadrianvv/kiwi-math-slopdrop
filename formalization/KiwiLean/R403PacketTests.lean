import KiwiLean.R403ColumnExtension
import KiwiLean.R403ColumnProbes
import KiwiLean.R403ScalarModulations
import KiwiLean.R403Transverse

/-! # Lifting a column to a larger invariant space

The test family contains the translated packet samples and is stable
under modulation. Its totality follows from the actual adjoint probes
and their density in each fibre, rather than a separate cyclicity input.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {L F G H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pull a multiplier back from frequency coordinates. -/
def physical (R : EndSec L G) : EndSec L G :=
  (Lp.fourierTransformₗᵢ L G).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    R ∘L (Lp.fourierTransformₗᵢ L G).toContinuousLinearEquiv.toContinuousLinearMap

lemma physical_apply (R : EndSec L G) (f : Sections L G) :
    physical R f = 𝓕⁻ (R (𝓕 f)) := rfl

lemma physical_adjoint (R : EndSec L G) : adj (physical R) = physical (adj R) := by
  ext1 f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,physical_apply,physical_apply,
    ← move_fourier, ← inner_conj_symm (𝓕⁻ _ : Sections L G),← move_fourier,
    inner_conj_symm,ContinuousLinearMap.adjoint_inner_left]

structure PacketTests (W : PacketSystem L F H) (B : PacketSystem L G H)
    (j : F →L[ℂ] G) (J : Sections L F →L[ℂ] Sections L G)
    (test : EndSec L G → EndSec L H → Prop) : Prop where
  jt : Acts J (fun _ => j)
  jiso : ∀ f, ‖j f‖ = ‖f‖
  vac : j W.v = B.v
  paired : PairedTests test
  twist : ∀ i, test (physical (B.R i)) (B.X i)
  norm : ∀ (y : L) (s : EndSec L G) (x : EndSec L H),
    Modulates s y → Modulates x y → ∀ R X, test R X →
      ∃ R' X', test R' X' ∧ s * R = R' * s ∧ x * X = X' * x

namespace PacketTests

variable {W : PacketSystem L F H} {B : PacketSystem L G H}
    {j : F →L[ℂ] G} {J : Sections L F →L[ℂ] Sections L G}
    {test : EndSec L G → EndSec L H → Prop}
    (T : PacketTests W B j J test)
    {P : EndSec L H}

include T

theorem vacuum (φ : 𝓢(L,ℂ)) : J (𝓕⁻ (packet φ W.v)) = 𝓕⁻ (packet φ B.v) := by
  rw [fourierInv_const_lift T.jt]
  congr 1
  apply Lp.ext
  filter_upwards [T.jt (packet φ W.v),packet_ae φ W.v, packet_ae φ B.v] with s h₁ h₂ h₃
  rw [h₁,h₂,map_smul,T.vac,h₃]

set_option maxHeartbeats 1300000 in
theorem total : PairedTests.Total test J := by
  intro S hs hi
  let : CompleteSpace S := hs.completeSpace_coe
  rw [← Submodule.eq_top_iff', ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have he (i : ℕ) (φ : 𝓢(L,ℂ)) :
      𝓕⁻ (star (B.R i) (packet φ B.v)) ∈ S := by
    have hh := hi _ _ (T.paired.adjoint _ _ (T.twist i)) (𝓕⁻ (packet φ W.v))
    rwa [T.vacuum,physical_adjoint,physical_apply,fourier_fourierInv_eq,
      ← ContinuousLinearMap.star_eq_adjoint] at hh
  have htest (i : ℕ) : ∀ᵐ x, ⟪𝓕 u x,B.D i x⟫ = ⟪𝓕 (0 : Sections L G) x,B.D i x⟫ := by
    apply schwartz_ext (B.test_locally_integrable _ _) (B.test_locally_integrable _ _)
    intro φ _
    rw [B.packet_test, B.packet_test, inner_zero_left, ← inner_conj_symm, hu _ (he i φ),
      map_zero]
  have hzero : 𝓕 u = 𝓕 (0 : Sections L G) := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr htest] with x hx
    apply ext_inner_right ℂ
    intro z
    apply (B.dense_D x).induction_on
      (p := fun v => ⟪𝓕 u x,v⟫ = ⟪𝓕 (0 : Sections L G) x,v⟫) z
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    exact hx
  exact (Lp.fourierTransformₗᵢ L G).injective hzero

set_option maxHeartbeats 1600000 in
theorem lifted_pair {C : Sections L F →L[ℂ] Sections L H}
    {U : Sections L G →L[ℂ] Sections L H} {c : Sections L H}
    (hc : W.Pair C c) (hu : PairedTests.Extends test J C U) : B.Pair U c := by
  have hl : WeakLocal C := WeakLocal.of_scalar hc.scalar
  have hw : WeakLocal U := by
    apply WeakLocal.of_modulations
    intro y s x hs hx f
    obtain ⟨r, hr⟩ := modulates_exists F y
    have hh := hu.normalizer T.total (T.jt.modulate hr hs)
      (fun z => (hl.pointwise hr hx z).symm) (T.norm y s x hs hx)
    exact congrArg (fun V : Sections L G →L[ℂ] Sections L H => V f) hh
  refine ⟨⟨fun hz hy => hw.pointwise hz hy,fun hz hy => hw.adjoint.pointwise hy hz,?_,?_⟩,?_⟩
  · intro i f
    have he := congrArg (fun V : Sections L G →L[ℂ] Sections L H => V (𝓕⁻ f))
      (hu.intertwines T.paired T.total (T.twist i))
    rwa [ContinuousLinearMap.comp_apply,physical_apply,fourier_fourierInv_eq] at he
  · intro i g
    have he := congrArg (fun V : Sections L H →L[ℂ] Sections L G => V g)
      (hu.intertwines_adj T.paired T.total (T.twist i))
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,physical_apply] at he
    rw [he,fourier_fourierInv_eq]
  · intro φ
    rw [← T.vacuum,hu.base T.paired]
    exact hc.column φ

set_option maxHeartbeats 1300000 in
theorem transverse (hp : IsStarProjection P) (halg : P ∈ W.alg)
    (hc : ∀ {C c}, W.Pair C c → P ∘L C = C → PairedTests.Compression test J P C) :
    W.system.TransverseLift B.system P := by
  intro A a ha
  change W.Pair A a at ha
  have he : P ∘L P ∘L A = P ∘L A := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact congrArg (fun X : EndSec L H => X ∘L A) hp.isIdempotentElem.eq
  have hh := ha.left halg
  have h := hc hh he
  obtain ⟨U,hu⟩ := T.paired.extend T.total hp he h
  refine ⟨U,T.lifted_pair hh hu,?_⟩
  intro x
  rw [hu.adjoint_projection T.total hp h,ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint P,hp.isSelfAdjoint.star_eq,
    ContinuousLinearMap.comp_apply]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [T.jt (adj A (P x))] with s hs
  rw [hs,T.jiso]

end PacketTests
end KiwiLean.R403.Trace
