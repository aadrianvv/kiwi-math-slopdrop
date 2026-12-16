import KiwiLean.R403CrossBands

/-!
# R403 Part II §3: integration of packet columns

The column maps only vary strongly, so they need not be Bochner
integrable in operator norm. We construct a bounded map by integrating
one test vector at a time and move both adjoint laws by duality.
-/
open MeasureTheory Filter Set SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403
local notation "adj" => ContinuousLinearMap.adjoint

namespace ColumnSystem
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closure under strongly integrable columns with integrable operator bound. -/
def IntegratesAt (C : ColumnSystem F H) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ {A : Ω → F →L[ℂ] H} {a : Ω → H} {k : Ω → ℂ} {b : Ω → ℝ},
    (∀ t, C.pair (A t) (a t)) → Integrable b μ →
    (∀ t f, ‖k t • A t f‖ ≤ b t * ‖f‖) →
    (∀ f, Integrable (fun t ↦ k t • A t f) μ) → Integrable (fun t ↦ k t • a t) μ →
    ∃ B, C.pair B (∫ t, k t • a t ∂μ)

def Integrates (C : ColumnSystem F H) : Prop := C.IntegratesAt (volume : Measure ℝ)
end ColumnSystem

namespace Trace.PacketSystem
variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H}

lemma Intertwines.scalar_left {A : Sections L F →L[ℂ] Sections L H}
    (h : W.Intertwines A) {Z : EndSec L F} {Y : EndSec L H} {φ : 𝓢(L, ℂ)}
    (hz : Scalar Z φ) (hy : Scalar Y φ) (f : Sections L F) :
    A (adj Z f) = adj Y (A f) := by
  apply ext_inner_right ℂ
  intro g
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    ← h.scalarAdj hz hy, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left]

lemma Intertwines.twist_left {A : Sections L F →L[ℂ] Sections L H}
    (h : W.Intertwines A) (i : ℕ) (f : Sections L F) :
    A (𝓕⁻ (adj (W.R i) f)) = adj (W.X i) (A (𝓕⁻ f)) := by
  apply ext_inner_left ℂ
  intro g
  rw [← ContinuousLinearMap.adjoint_inner_left, ← move_fourier,
    ContinuousLinearMap.adjoint_inner_right, ← h.twistAdj, move_fourier,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem integrates_at (W : PacketSystem L F H) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : W.system.IntegratesAt μ := by
  intro A a k b hc hb hle hi ha
  change ∀ t, W.Pair (A t) (a t) at hc
  let Z : Sections L F →ₗ[ℂ] Sections L H := {
    toFun := fun f ↦ ∫ t, k t • A t f ∂μ
    map_add' := by
      intro f g
      simp only [map_add, smul_add, integral_add (hi f) (hi g)]
    map_smul' := by
      intro c f
      simp only [RingHom.id_apply, map_smul, smul_comm (k _) c, integral_smul] }
  have hn (f : Sections L F) : ‖Z f‖ ≤ (∫ t, b t ∂μ) * ‖f‖ := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hb.mul_const _) (Eventually.of_forall fun t ↦ hle t f)
  let B := Z.mkContinuous _ hn
  have he (f) : B f = ∫ t, k t • A t f ∂μ := rfl
  refine ⟨B, ?_⟩
  change W.Pair B _
  refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
  · intro R Y φ hr hy f
    rw [he, he, ← Y.integral_comp_comm (hi f)]
    simp only [map_smul, (hc _).scalar hr hy]
  · intro R Y φ hr hy g
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      he, he, ← (adj Y).integral_comp_comm (hi f)]
    simp only [map_smul, (hc _).scalar_left hr hy]
  · intro i f
    rw [he, he, ← (W.X i).integral_comp_comm (hi (𝓕⁻ f))]
    simp only [map_smul, (hc _).twist]
  · intro i g
    apply ext_inner_right ℂ
    intro f
    rw [move_fourier, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right (W.R i), move_fourier, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right (W.X i), he, he,
      ← (adj (W.X i)).integral_comp_comm (hi (𝓕⁻ f))]
    simp only [map_smul, (hc _).twist_left]
  · intro φ
    obtain ⟨Y,hy⟩ := scalar_exists H (𝓕⁻ φ)
    rw [he]
    simp_rw [(hc _).packet_eq hy, ← map_smul]
    rw [Y.integral_comp_comm ha]
    exact hy _

theorem integrates (W : PacketSystem L F H) : W.system.Integrates := W.integrates_at volume

#print axioms integrates
end Trace.PacketSystem
end KiwiLean.R403
