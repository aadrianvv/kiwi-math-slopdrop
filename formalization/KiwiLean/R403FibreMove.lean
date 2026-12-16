import KiwiLean.R403FibreMotion

/-!
# R403 Part II §3: moving columns by simultaneous Koopman motion

The normal action conjugates a sampled twist into another translated
invariant coefficient, not in general another *sample*. This is where
extension to all twists is essential.
-/
open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403

namespace Cotlar.Motion
variable {E H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : E → H →L[ℂ] H}

lemma undo (h : Motion U) (y : E) (x : H) : U y (U (-y) x) = x := by
  rw [← mul_apply_eq_comp, ← h.add, add_neg_cancel,h.zero,one_apply_eq_self]

end Cotlar.Motion

namespace Trace.PacketSystem
open Cotlar
local notation "adj" => ContinuousLinearMap.adjoint
variable {E H F L : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : E → EndSec L H} {N : E → EndSec L F} {T : E → H →L[ℂ] H} {S : E → F →L[ℂ] F}
    {D : PacketSystem L F H}

set_option maxHeartbeats 1400000 in
theorem move (hm : Motion M) (hn : Motion N)
    (ht : ∀ y, Acts (M y) (fun _ ↦ T y)) (hs : ∀ y, Acts (N y) (fun _ ↦ S y))
    {A : Sections L F →L[ℂ] Sections L H} {u : Sections L H}
    (ha : D.Pair A u) (hv : ∀ y, S y D.v = D.v)
    (Z : ℕ → EndSec L H) (hx : ∀ i g, D.X i g = 𝓕⁻ (Z i (𝓕 g)))
    (y : E)
    (hw : ∀ i,
      (∀ f, A (𝓕⁻ ((N (-y) * D.R i * N (- -y)) f)) =
        𝓕⁻ ((M (-y) * Z i * M (- -y)) (𝓕 (A (𝓕⁻ f))))) ∧
      (∀ g, 𝓕 (adj A (𝓕⁻ ((M (-y) * Z i * M (- -y)) g))) =
        (N (-y) * D.R i * N (- -y)) (𝓕 (adj A (𝓕⁻ g))))) :
    D.Pair (M y ∘L A ∘L N (-y)) (M y u) := by
  have he (g) : adj (M y ∘L A ∘L N (-y)) g = N y (adj A (M (-y) g)) := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      hm.adj y,hn.adj (-y),neg_neg]
    rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro R Y φ hr hy f
    have e₁ : R (N (-y) f) = N (-y) (R f) :=
      congrArg (fun Q : EndSec L F ↦ Q f) ((hs (-y)).commute_scalar hr).eq
    simp only [ContinuousLinearMap.comp_apply,← e₁,ha.scalar hr hy]
    exact congrArg (fun Q : EndSec L H ↦ Q (A (N (-y) f)))
      ((ht y).commute_scalar hy).eq.symm
  · intro R Y φ hr hy g
    have e₂ : Y (M (-y) g) = M (-y) (Y g) :=
      congrArg (fun Q : EndSec L H ↦ Q g) ((ht (-y)).commute_scalar hy).eq
    rw [he,he,← e₂,ha.scalarAdj hr hy]
    exact congrArg (fun Q : EndSec L F ↦ Q (adj A (M (-y) g)))
      ((hs y).commute_scalar hr).eq.symm
  · intro i f
    have hh := (hw i).1 (N (-y) f)
    simp only [mul_apply_eq_comp, neg_neg, hn.undo] at hh
    simp only [ContinuousLinearMap.comp_apply]
    rw [fourierInv_const_lift (hs (-y)), hh, ← fourierInv_const_lift (ht (-y)),
      hm.undo,hx,fourier_const_lift (ht y),fourierInv_const_lift (hs (-y))]
  · intro i g
    have hh := (hw i).2 (M (-y) (𝓕 g))
    simp only [mul_apply_eq_comp, neg_neg, hm.undo] at hh
    rw [← fourierInv_const_lift (ht (-y)) (𝓕 g),fourierInv_fourier_eq] at hh
    rw [he,he,hx, fourierInv_const_lift (ht (-y)),fourier_const_lift (hs y),
      hh,hn.undo,fourier_const_lift (hs y)]
  · intro φ
    have hj : N (-y) (𝓕⁻ (packet φ D.v)) = 𝓕⁻ (packet φ D.v) := by
      apply Lp.ext
      filter_upwards [hs (-y) (𝓕⁻ (packet φ D.v)),packet_inv_ae φ D.v] with s h₁ h₂
      rw [h₁,h₂,map_smul,hv]
    simp only [ContinuousLinearMap.comp_apply,hj]
    filter_upwards [ht y (A (𝓕⁻ (packet φ D.v))),ht y u,ha.column φ] with s h₁ h₂ h₃
    rw [h₁,h₂,h₃,map_smul]

#print axioms move
end Trace.PacketSystem

namespace Transfer.Action.FibreMotion
open Trace Cotlar
local notation "adj" => ContinuousLinearMap.adjoint

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {t : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ

variable (M : FibreMotion a L F) {D : PacketData a F v t}
include M

set_option maxHeartbeats 2200000 in
theorem move_pair [SeparableSpace H]
    (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    {A : Sections L F →L[ℂ] Sections L H} {u : Sections L H}
    (ha : D.toTracePackets.Pair A u) (y : E) :
    D.toTracePackets.Pair (M.W y ∘L A ∘L M.V (-y)) (M.W y u) := by
  obtain ⟨J,hj⟩ := Acts.const L F.subtypeL
  exact PacketSystem.move M.full M.base M.outer M.inner ha
    (M.vacuum hv) D.Z D.twist_apply y fun i ↦
      D.intertwines_all ha.toIntertwines hj (M.conjugate_twist (D.twistsBy i) (-y))
        (M.conjugate_inclusion hj (D.inclusion J hj i) (-y))

#print axioms move_pair
end Transfer.Action.FibreMotion
end KiwiLean.R403
