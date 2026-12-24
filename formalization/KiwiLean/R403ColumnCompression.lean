import KiwiLean.R403PhysicalCompression
import KiwiLean.R403TwistCompression

/-!
# R403 Part II §4: compression of a full column by one transverse test

The projected translate acts on both spaces. On the inner space it is
the adjoint compression by the inclusion. On the outer space its double
compression is unchanged. Intertwining the projected translate therefore
identifies the two operations on the range of the column.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E X I I' I'' L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {α : I → E} {β : I' → E} {n : I'' → E} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "G" => normalSpace a α 0
local notation "F" => normalSpace a n 0

set_option maxHeartbeats 1000000 in
theorem column_compression [IsFiniteMeasure μ] [SeparableSpace H]
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (he : F = normalSpace a (Sum.elim α β) 0)
    {b : H} (hb : b ∈ G) {c : ℝ} (hC : 0 ≤ c) (hb' : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ c)
    {K : Sections L G →L[ℂ] Sections L H} (hk : Acts K (fun _ ↦ (G).subtypeL))
    {j : F →L[ℂ] G} (hj : ∀ f : F, (j f : H) = f)
    {J : Sections L F →L[ℂ] Sections L G} (hJ : Acts J (fun _ ↦ j))
    {N : EndSec L G} {Z : EndSec L H} (hZ : TwistsBy a t b Z)
    (hi : ∀ f, K (N f) = Z (K f))
    {P : EndSec L H} {z : E} [CompleteSpace (normalSpace a β z)]
    (hP : Acts P (fun _ ↦ (normalSpace a β z).starProjection))
    {v : F} (D : PacketData a F v t)
    {C : Sections L F →L[ℂ] Sections L H} {u : Sections L H}
    (hc : D.toTracePackets.Pair C u) (hpc : P ∘L C = C) (f : Sections L F) :
    P (physical Z (C f)) = C (adj J (physical N (J f))) := by
  have hex := @Acts.const F H inferInstance inferInstance inferInstance inferInstance L
    inferInstance inferInstance inferInstance inferInstance inferInstance (F).subtypeL
  let U := hex.choose
  have hu : Acts U (fun _ ↦ (F).subtypeL) := hex.choose_spec
  have hx := TwistsBy.realize (α := α) (t := t) hT hb hC hb' hZ
  let M := hx.choose
  have hz : Acts Z M := hx.choose_spec.1
  have hm := hx.choose_spec.2
  have hy := common_twist (n := n) hT t hC hb' hu
  let M' := hy.choose
  let Z' := hy.choose_spec.choose
  let R' := hy.choose_spec.choose_spec.choose
  have h := hy.choose_spec.choose_spec.choose_spec
  have hz' : Acts Z' M' := h.1
  have hm' := h.2.1
  have hi' : ∀ f, U (R' f) = Z' (U f) := h.2.2.1
  have hw := h.2.2.2
  let b' : F := ⟨(F).starProjection b,Submodule.starProjection_apply_mem _ _⟩
  have h₁ := character_section_compression (t := t) (z := z) he hb hz hm hz' hm' hP
  have h₂ := adjoint_compression (t := t) he hb hk hj hJ hz hm hi hu hz' hm' hi'
  have h₃ := (D.intertwines_all (b := b') hc.toIntertwines hu hw hi').1
  exact physical_compression hP hJ hpc h₁ h₂ h₃ f

#print axioms column_compression
end KiwiLean.R403.Transfer.Action
