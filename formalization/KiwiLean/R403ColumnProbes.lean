import KiwiLean.R403GramSplit

/-!
# R403 Part II §3: probes determining invariant section vectors

All column maps send a common test vector z to a bounded-operator
evaluation Y a on the corresponding column vector. The adjoint twists
of vacuum packets give a family of such tests separating all vectors.
-/
open MeasureTheory Filter SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403
local notation "adj" => ContinuousLinearMap.adjoint

namespace ColumnSystem
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Probe (C : ColumnSystem F H) (z : F) : Prop :=
  ∃ Y : H →L[ℂ] H, ∀ {A a}, C.pair A a → A z = Y a

def Separates (C : ColumnSystem F H) : Prop :=
  ∀ {x y : F}, (∀ z, C.Probe z → ⟪z,x⟫ = ⟪z,y⟫) → x = y
end ColumnSystem

namespace Trace.PacketSystem
variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : PacketSystem L F H)

theorem adjoint_probe (i : ℕ) (φ : 𝓢(L, ℂ)) :
    W.system.Probe (𝓕⁻ (star (W.R i) (packet φ W.v))) := by
  obtain ⟨Y,hy⟩ := scalar_exists H (𝓕⁻ φ)
  refine ⟨star (W.X i) * Y, fun {A a} ha ↦ ?_⟩
  change W.Pair A a at ha
  apply ext_inner_left ℂ
  intro g
  rw [mul_apply_eq_comp, ← ha.packet_eq hy, ← ContinuousLinearMap.adjoint_inner_left,
    ← move_fourier, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← ha.twistAdj, move_fourier, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma packet_test (g : Sections L F) (i : ℕ) (φ : 𝓢(L, ℂ)) :
    (∫ x, φ x • ⟪𝓕 g x,W.D i x⟫) =
      ⟪g,𝓕⁻ (star (W.R i) (packet φ W.v))⟫ := by
  rw [← move_fourier, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.adjoint_acts i φ] with x hx
  rw [hx, inner_smul_right, smul_eq_mul]

lemma test_locally_integrable (g : Sections L F) (i : ℕ) :
    LocallyIntegrable fun x ↦ ⟪𝓕 g x,W.D i x⟫ := by
  have hm : MemLp (fun x ↦ ⟪𝓕 g x,W.D i x⟫) 2 := by
    refine (Lp.memLp (𝓕 g)).of_le_mul (c := ‖W.B i 0‖)
      ((Lp.aestronglyMeasurable _).inner (W.continuous_D i).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by
      simpa only [W.lengths, mul_comm] using norm_inner_le_norm (𝕜 := ℂ) (𝓕 g x) (W.D i x)
  exact hm.locallyIntegrable (by norm_num)

theorem separates : W.system.Separates := by
  intro f g h
  have htest (i : ℕ) : ∀ᵐ x, ⟪𝓕 f x,W.D i x⟫ = ⟪𝓕 g x,W.D i x⟫ := by
    apply schwartz_ext (W.test_locally_integrable f i) (W.test_locally_integrable g i)
    intro φ _
    rw [W.packet_test, W.packet_test, ← inner_conj_symm, h _ (W.adjoint_probe i φ), inner_conj_symm]
  have he : 𝓕 f = 𝓕 g := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr htest] with x hx
    apply ext_inner_right ℂ
    intro z
    apply (W.dense_D x).induction_on (p := fun v ↦ ⟪𝓕 f x,v⟫ = ⟪𝓕 g x,v⟫) z
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    exact hx
  have hh := congrArg (fun z : Sections L F ↦ (𝓕⁻ z : Sections L F)) he
  simpa only [fourierInv_fourier_eq] using hh

#print axioms separates
end Trace.PacketSystem
end KiwiLean.R403
