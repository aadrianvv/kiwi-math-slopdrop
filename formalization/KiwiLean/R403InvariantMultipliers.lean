import KiwiLean.R403InvariantSamples

/-! # R403: lifting translated bounded samples to multiplication operators

The multiplier at x is conjugated from a single bounded multiplier by
the Koopman translation through t x. This gives joint continuity on
vectors, even for merely measurable bounded samples.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action.Invariant

open Trace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} {a : Action E μ} {I : Type*} {normal : I → E}
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)}
local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint


omit [NormedSpace ℝ E] in
private theorem joint
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) :
    Continuous (fun p : E × H ↦ a.koopman p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun y => (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ
      (a.τ y) (a.preserving y)).isometry.lipschitzWith) hT

def transport (a : Action E μ) (t : L →L[ℝ] E) (D : H →L[ℂ] H) (x : L) : H →L[ℂ] H :=
  a.koopman (t x) ∘L D ∘L a.koopman (-t x)

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
private theorem transport_continuous
    (t : L →L[ℝ] E) (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) (D : H →L[ℂ] H) :
    Continuous (fun p : L × H ↦ transport a t D p.1 p.2) := by
  have ht := t.continuous.comp (continuous_fst (Y := H))
  exact (joint hT).comp (ht.prodMk
    (D.continuous.comp ((joint hT).comp (ht.neg.prodMk continuous_snd))))

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
private theorem transport_bound
    (a : Action E μ) (t : L →L[ℝ] E) (D : H →L[ℂ] H) (x : L) (g : H) :
    ‖transport a t D x g‖ ≤ ‖D‖ * ‖g‖ := by
  change ‖a.koopman _ (D (a.koopman _ g))‖ ≤ _
  rw [a.norm_koopman]
  exact (D.le_opNorm _).trans_eq (by rw [a.norm_koopman])

variable (levels : ∀ g : Lp ℂ 2 μ, g ∈ F ↔ ∀ h : I, ∀ᵐ ω ∂μ, g (a.τ (normal h) ω) = g ω)

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
private theorem transport_apply (t : L →L[ℝ] E)
    {f : F} {D : H →L[ℂ] H} (hD : ∀ g, ∀ᵐ ω ∂μ, D g ω = (f : H) ω * g ω)
    (x : L) (g : H) :
    ∀ᵐ ω ∂μ, transport a t D x g ω = (moved levels (t x) f : H) ω * g ω := by
  filter_upwards [a.coe_koopman (t x) (D (a.koopman (-t x) g)),
    (a.preserving (t x)).quasiMeasurePreserving.ae (hD (a.koopman (-t x) g)),
    (a.preserving (t x)).quasiMeasurePreserving.ae (a.coe_koopman (-t x) g),
    a.coe_koopman (t x) f] with ω h₁ h₂ h₃ h₄
  change a.koopman _ (D (a.koopman _ g)) ω = a.koopman _ (f : H) ω * g ω
  rw [h₁, h₂, h₃, ← a.add, neg_add_cancel, a.τ_zero, h₄]

include levels in
omit [NormedSpace ℝ E] in
private theorem restrict_multiplier
    {m : F} {D : H →L[ℂ] H} (hD : ∀ g, ∀ᵐ ω ∂μ, D g ω = (m : H) ω * g ω)
    (g : F) : D (g : H) ∈ F := by
  apply (levels _).mpr
  intro h
  filter_upwards [hD g, (a.preserving (normal h)).quasiMeasurePreserving.ae (hD g),
    (levels _).mp m.2 h, (levels _).mp g.2 h] with ω ho hp hm hg
  rw [hp, hm, hg, ho]

private theorem lift_joint {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (M : L → D →L[ℂ] D) (hc : Continuous (fun p : L × D => M p.1 p.2))
    {c : ℝ} (hn : ∀ x g, ‖M x g‖ ≤ c * ‖g‖) : ∃ Z : EndSec L D, Acts Z M :=
  Acts.lift (W := M) (c := c) (fun g => hc.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable g))) (Eventually.of_forall hn)

set_option maxHeartbeats 1350000 in
theorem lifts (t : L →L[ℝ] E) (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (f : F) (hb : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖(f : H) ω‖ ≤ C) :
    ∃ (M : L → H →L[ℂ] H) (Z : EndSec L H) (m : L → F →L[ℂ] F) (R : EndSec L F),
      Acts Z M ∧ Acts R m ∧
        (∀ x g, ∀ᵐ ω ∂μ, M x g ω = (moved levels (t x) f : H) ω * g ω) ∧
          ∀ x (g : F), (m x g : H) = M x g := by
  obtain ⟨_, hb⟩ := hb
  obtain ⟨D,hD⟩ := Band.multiplier (Lp.stronglyMeasurable (f : H)).measurable hb
  let M := transport a t D
  have hc : Continuous (fun p : L × H ↦ M p.1 p.2) := transport_continuous t hT D
  have hn := transport_bound a t D
  obtain ⟨Z,hZ⟩ := lift_joint M hc hn
  have he := transport_apply levels t hD
  let m := fun x => ((M x).comp F.subtypeL).codRestrict F
    (restrict_multiplier levels (he x))
  have hcm : Continuous (fun p : L × F ↦ m p.1 p.2) :=
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  obtain ⟨R,hR⟩ := lift_joint m hcm (c := ‖D‖) (fun x g => hn x g)
  exact ⟨M, Z, m, R, hZ, hR, he, fun _ _ => rfl⟩

end KiwiLean.R403.Transfer.Action.Invariant
