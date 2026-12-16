import KiwiLean.R403LiftedCuts
import KiwiLean.R403BoundaryGap
import KiwiLean.R403SignedJump

/-! # The second crossing on the Hilbert space of sections

Both triples use the same stationary operator and the same lifted
spectral cuts. The norm and signed-difference identities are obtained
on the full space of sections. The trace-compactness estimate is
separate.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403.RidgeFrame

open Trace

variable {E T H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [MeasurableSpace T] [BorelSpace T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Finite ι] {K : Set E} {S : Slab E T ι}
    {l : T →L[ℝ] ℝ} {w : T} {d : E} (B : RidgeFrame K S l w d)
    {P : Set E → H →L[ℂ] H} {I : TracedIdeal (EndSec l.ker H)}
    (Q : LiftedCuts P (S.tangent.comp l.ker.subtypeL) I)

include B

theorem crossing (μ : Measure E) [μ.IsAddHaarMeasure] {M : E → H →L[ℂ] H}
    {γ : ℝ} (hP : Spectral P) (hM : Continuous M) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ)
    {R : EndSec l.ker H} (hr : Acts R (fun s => M (S.p + S.tangent s)))
    (hrp : IsStarProjection R) (hrm : R ∈ I.alg) {m : E} (hm : S.RegularMotion m) :
    Crossing I R (Q.cut (S.middle m)) (Q.cut (S.border m 0)) (Q.cut (S.border m S.width)) := by
  have hc := S.measurable_middle m
  have ha := S.measurable_border m 0
  have hd := S.measurable_border m S.width
  have hgap (b : ℝ) (hb : b = 0 ∨ b = S.width) :
      ‖Q.cut (S.middle m) + Q.cut (S.border m b) - R‖ < 1 := by
    refine lt_of_le_of_lt ((Q.acts _ hc).bound (Q.acts _ (S.measurable_border m b)) hr hγ ?_) hlt
    exact Eventually.of_forall fun s =>
      S.second_gap μ (S.describes_of_closed B.closed) hm hP hM hγ hcmp (S.tangent s) hb
  exact ⟨hrm,Q.mem _ hc,Q.mem _ ha,Q.mem _ hd,hrp,Q.proj _ hc,Q.proj _ ha,Q.proj _ hd,
    Q.orthogonal hP hc ha (S.disjoint_middle_border m (Or.inl rfl)),
    Q.orthogonal hP hc hd (S.disjoint_middle_border m (Or.inr rfl)),
    hgap 0 (Or.inl rfl),hgap S.width (Or.inr rfl)⟩

theorem operator_jumps [SeparableSpace H] (hc : IsClosed K)
    {v : T} (hv : 0 < l v) (hm : S.RegularMotion (S.tangent v)) (hP : Spectral P) :
    Q.cut (S.border (S.tangent v) 0) - Q.cut (S.border (-S.tangent v) 0) =
      Q.cut (S.parallelBand l K 0) - Q.cut (S.parallelBand l K (S.tangent w)) ∧
    Q.cut (S.border (S.tangent v) S.width) - Q.cut (S.border (-S.tangent v) S.width) =
      Q.cut (S.parallelBand l K (d-S.tangent w)) - Q.cut (S.parallelBand l K d) := by
  have he := (S.ae_exceptional l hP volume).mono fun s hz => B.fibre_jumps hc hv hm hP s hz
  have hb (a : E) := (S.closed_parallelBand l hc a).measurableSet
  exact ⟨Q.signed (S.measurable_border _ _) (S.measurable_border _ _) (hb _) (hb _)
      (he.mono fun _ h => h.1),
    Q.signed (S.measurable_border _ _) (S.measurable_border _ _) (hb _) (hb _)
      (he.mono fun _ h => h.2)⟩

end KiwiLean.R403.RidgeFrame
