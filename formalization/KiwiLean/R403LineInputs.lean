import KiwiLean.R403LineBlock
import KiwiLean.R403TransverseReduction

/-! # The two analytic conditions for one normal line

Both conditions use the actual single-line invariant packet system.
First, M and the open half-spaces propagate row bounds. Second,
restriction of a column to one character of a transverse line admits
the controlled lift. All other data, including the existence of seeds,
are constructed here or in the geometric crossing package.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.RidgePacket

open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {f : E →L[ℝ] ℝ} {S : Slab E f.ker ι} {l : f.ker →L[ℝ] ℝ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (q : RidgePacket a S l P M)

local notation "H" => Lp ℂ 2 μ

def Propagation (α : ℝ →L[ℝ] E) : Prop :=
  ∀ v : normalSpace a (α : ℝ → E) 0, (∀ᵐ ω ∂μ, (v : H) ω = 1) →
    ∀ D : PacketData (L := l.ker) a (normalSpace a (α : ℝ → E) 0) v
      ((2 * π) • (S.tangent.comp l.ker.subtypeL : l.ker →L[ℝ] E)),
    ∀ b : D.toTracePackets.system.Seeds,
      q.R ∈ D.toTracePackets.system.stable b D.toTracePackets.additive ∧
      ∀ (h : E →L[ℝ] ℝ) (z : ℝ),
        q.cuts.cut {θ | h θ < z} ∈ D.toTracePackets.system.stable b D.toTracePackets.additive

def RightLift (α β : ℝ →L[ℝ] E) : Prop :=
  ∀ v : normalSpace a (α : ℝ → E) 0, (∀ᵐ ω ∂μ, (v : H) ω = 1) →
    ∀ D : PacketData (L := l.ker) a (normalSpace a (α : ℝ → E) 0) v
      ((2 * π) • (S.tangent.comp l.ker.subtypeL : l.ker →L[ℝ] E)),
    ∀ _ : D.toTracePackets.system.Seeds,
    ∀ (g : ℝ) (Z : EndSec l.ker H),
      Acts Z (fun _ => P {θ | β.adjoint θ = g}) →
      IsStarProjection Z → Z ∈ q.data.toTracePackets.alg →
        q.data.toTracePackets.system.TransverseLift D.toTracePackets.system Z

set_option maxHeartbeats 3200000 in
theorem transverse_of_line [IsProbabilityMeasure μ] [SeparableSpace H]
    {α β : ℝ →L[ℝ] E} (hS : S.tangent = f.ker.subtypeL)
    (hT : ∀ x, Continuous (fun y => a.koopman y x))
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    (hn : ∀ x y, inner ℝ (α x) (α y) = inner ℝ x y)
    (hz : ∀ r (x : l.ker), inner ℝ (α r) (S.tangent x) = 0)
    (hprop : q.Propagation α) (hlift : q.RightLift α β) : q.TransverseBound α β := by
  let t : l.ker →L[ℝ] E := S.tangent.comp l.ker.subtypeL
  have he : t = RidgeChart.J f l := by dsimp only [t]; rw [hS]; rfl
  have hi (x y : l.ker) : inner ℝ (t x) (t y) = inner ℝ x y := by rw [he]; rfl
  obtain ⟨_,v,hv,⟨D⟩⟩ := normal_packet_data (L := l.ker) a (α : ℝ → E)
    ((2 * π) • t) hT
  obtain ⟨b⟩ := D.line_seeds hv hi hp ht
  obtain ⟨hr,hcut⟩ := hprop v hv D b
  refine ⟨_,hr,hcut,?_⟩
  intro g h B hb A Z V ha hA hm hz' hZ hem hw hv'
  have hl : q.data.toTracePackets.system.TransverseLift D.toTracePackets.system Z :=
    hlift v hv D b h Z hz' hZ hem
  have ha' : Acts A (fun x => P (translatedBand α.adjoint
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := l.ker) (F := E) t) g B x)) := by
    rw [he]
    exact ha
  exact D.line_block q.seeds b hi hn hz hp ht hb ha' hA hm hl hZ hem hw hv'

end KiwiLean.R403.RidgePacket
