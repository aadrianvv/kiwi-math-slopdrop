import KiwiLean.R403LineInputs
import KiwiLean.R403StationaryStable

/-! # R403 Part II §3–4: propagation for every ridge and every transverse line -/
set_option autoImplicit false
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.RidgePacket
open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {f : E →L[ℝ] ℝ} {S : Slab E f.ker ι} {l : f.ker →L[ℝ] ℝ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {M B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {k : Kernel E X} {K : Set E} {ρ : Measure E} [ρ.IsAddHaarMeasure] {γ : ℝ}
    (q : RidgePacket a S l P M)

local notation "H" => Lp ℂ 2 μ

set_option maxHeartbeats 1000000 in
theorem propagation [SeparableSpace H] (d : a.Realization k K ρ B M P γ)
    (hS : S.tangent = f.ker.subtypeL) (α : ℝ →L[ℝ] E) : q.Propagation α := by
  let t : l.ker →L[ℝ] E := S.tangent.comp l.ker.subtypeL
  have he : t = RidgeChart.J f l := by dsimp only [t]; rw [hS]; rfl
  have hi (x y : l.ker) : inner ℝ (t x) (t y) = inner ℝ x y := by rw [he]; rfl
  have levels (w : H) : w ∈ normalSpace a (α : ℝ → E) 0 ↔
      ∀ i, ∀ᵐ ω ∂μ, w (a.τ (α i) ω) = w ω := by
    simpa [normalWeight] using (normalSpace_iff a (α : ℝ → E) 0 w)
  -- Supply the section spaces and instances explicitly to keep Lean from
  -- unfolding the full packet system during unification of the seed type.
  intro v hv D s
  constructor
  · have hb (y : E) : ∃ u : X → ℂ, Measurable u ∧ (∃ C : ℝ, ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) ∧
        ∀ w, ∀ᵐ ω ∂μ, B y w ω = u ω * w ω :=
      ⟨fun ω ↦ k.k ω y,k.measurable.comp (measurable_id.prodMk measurable_const),
        ⟨k.C,Eventually.of_forall fun ω ↦ k.bound ω y⟩, d.multiplier y⟩
    exact @PacketData.multiplier_stable E X l.ker inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance μ inferInstance inferInstance inferInstance
      inferInstance inferInstance a (S.tangent.comp l.ker.subtypeL : l.ker →L[ℝ] E)
      (normalSpace a (α : ℝ → E) 0) inferInstance v inferInstance D hv ℝ
      (α : ℝ → E) levels hi s ρ inferInstance M B d.formula hb S.p q.R q.acts
  · intro h z
    have hm : MeasurableSet {θ | h θ < z} := measurableSet_lt h.continuous.measurable measurable_const
    exact @PacketData.halfspace_stable E X l.ker inferInstance inferInstance inferInstance
      inferInstance μ inferInstance inferInstance inferInstance inferInstance inferInstance
      a (S.tangent.comp l.ker.subtypeL : l.ker →L[ℝ] E)
      (normalSpace a (α : ℝ → E) 0) inferInstance v inferInstance inferInstance inferInstance
      D hv ℝ (α : ℝ → E) levels d.formula.action hi P d.projections d.moments s h z
      (q.cuts.cut {θ | h θ < z}) (q.cuts.acts _ hm)

#print axioms propagation
end KiwiLean.R403.RidgePacket
