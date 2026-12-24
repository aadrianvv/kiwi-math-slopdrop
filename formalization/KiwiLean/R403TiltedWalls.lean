import KiwiLean.R403FinitePlanes
import KiwiLean.R403RidgeChart

/-! # Reduction to distinct normal characters

The opposite border is supported on a bounded tangential band and
at one height. The middle difference factors modulo a null cut
through the finitely many tilted planes containing the ridge direction.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403.Slab

open Trace

variable {E T H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] (S : Slab E T ι)
    (l : T →L[ℝ] ℝ)

def tilted (i : ι) : Prop := ∀ u : l.ker, S.wall i (S.tangent u) = 0

def plane (i : ι) : Set E := {z | S.wall i z = S.cap i}

def front : Set E := {z | S.height z = S.width}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {I : TracedIdeal (EndSec l.ker H)}
    (Q : LiftedCuts P (S.tangent.comp l.ker.subtypeL) I)

omit [FiniteDimensional ℝ E] [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T] in
theorem measurable_plane (i : ι) : MeasurableSet (S.plane i) :=
  (isClosed_eq (S.wall i).continuous continuous_const).measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T] in
theorem measurable_front : MeasurableSet S.front :=
  (isClosed_eq S.height.continuous continuous_const).measurableSet

variable [Finite ι]

theorem compact_of_tilted [SeparableSpace H] (hP : Spectral P)
    {W : EndSec l.ker H} (v : T)
    (hp : ∀ i, S.tilted l i → W * Q.cut (S.plane i) ∈ I.comp) :
    W * (Q.cut (S.middle (S.tangent v)) - Q.cut (S.middle (-S.tangent v))) ∈ I.comp := by
  rw [← map_neg S.tangent v]
  refine Q.compact_of_planes hP (fun i : {i // S.tilted l i} => S.plane i)
    (fun i => S.measurable_plane i) (fun i => hp _ i.property)
    (S.measurable_middle _) (S.measurable_middle _)
    (N := S.exceptional l) ?_ (S.ae_exceptional l hP volume) ?_
  · intro s
    change MeasurableSet (fibreCut (S.tangent s) (S.exceptional l))
    rw [S.exceptional_fibre l]
    exact (S.transverseSlab l).measurable_bad s
  intro z hz h
  constructor <;> intro ha <;> by_contra hb
  · obtain ⟨i,hi,he⟩ := S.middle_change l hz (v := v) (w := -v) ⟨ha,hb⟩
    exact h ⟨i,hi⟩ he
  · obtain ⟨i,hi,he⟩ := S.middle_change l hz (v := -v) (w := v) ⟨ha,hb⟩
    exact h ⟨i,hi⟩ he

omit [FiniteDimensional ℝ E] in
theorem border_band (hP : Spectral P) {K : Set E} (hc : IsCompact K)
    (hk : S.ClosedDescription K) (j : E →L[ℝ] l.ker) :
    ∃ B : Set l.ker, IsCompact B ∧ ∀ m : E,
      Q.cut (S.border m S.width) * Q.cut {z | S.height z = S.width ∧ j z ∈ B} =
        Q.cut (S.border m S.width) := by
  let B := (fun x => j (x-S.p)) '' K
  have hb : IsCompact B := hc.image (j.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨B,hb,fun m => ?_⟩
  have hm : MeasurableSet {z | S.height z = S.width ∧ j z ∈ B} :=
    S.measurable_front.inter (j.continuous.measurable hb.measurableSet)
  rw [Q.inter hP (S.measurable_border _ _) hm,inter_eq_self_of_subset_left]
  intro z hz
  exact ⟨hz.1,S.p+z,S.border_mem hk (Or.inr rfl) hz,by dsimp only; rw [add_sub_cancel_left]⟩

end KiwiLean.R403.Slab
