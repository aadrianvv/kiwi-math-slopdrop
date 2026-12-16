import KiwiLean.R403HighPass
import KiwiLean.R403PacketTrace

/-!
# R403 Part II §4: relative compactness from the square-root row estimate

Instead of choosing orthogonal copies in an infinite-trace projection,
test the continuous high-pass filter U of T*T on finite subfamilies
of the actual Parseval columns. Square-root growth forces U to be
relative Hilbert–Schmidt. Thus TU² is traceable, and approximates T.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

namespace TraceFrame

variable {ι F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : TraceFrame ι F H} {T : H →L[ℂ] H}

def RowBound (D : TraceFrame ι F H) (T : H →L[ℂ] H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ U ∈ D.alg, ‖U‖ ≤ 1 → ∀ s : Finset ι,
    ∑ i ∈ s, ‖T (U (D.x i))‖ ^ 2 ≤ C * √(∑ i ∈ s, ‖U (D.x i)‖ ^ 2)

private lemma bound_row {a m C : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : a * m ≤ C * √m) : m ≤ (C / a) ^ 2 := by
  rcases hm.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact sq_nonneg _
  have hs : √m ≤ C / a := by
    apply (le_div_iff₀ ha).mpr
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h₀)
    rw [mul_comm _ a, mul_assoc, Real.mul_self_sqrt hm]
    exact h
  exact (Real.sq_sqrt hm).symm.le.trans
    ((sq_le_sq₀ (Real.sqrt_nonneg m) (div_nonneg hC ha.le)).mpr hs)

lemma RowBound.hs_window (h : D.RowBound T) {a : ℝ} (ha : 0 < a)
    (hw : HighPass.window T a ∈ D.alg) : D.HS (HighPass.window T a) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨hw, summable_of_sum_le (c := (C / a) ^ 2) (fun _ ↦ sq_nonneg _) ?_⟩
  intro s
  apply bound_row ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ ↦ HighPass.lower_window T ha (D.x i))).trans
    (h _ hw (HighPass.window_norm _ _) s)

theorem compact_of_row_bound (hT : T ∈ D.alg) (h : D.RowBound T)
    (hw : ∀ a : ℝ, 0 < a → HighPass.window T a ∈ D.alg) : T ∈ D.ideal.comp := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let a := ε ^ 2 / 4
  have ha : 0 < a := by unfold a; positivity
  have hh := h.hs_window ha (hw a ha)
  refine ⟨_, finite_left hT (hh.mul hh), ?_⟩
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  exact (HighPass.upper_window T ha).trans_lt (by unfold a; nlinarith)

#print axioms compact_of_row_bound
end TraceFrame

lemma HighPass.window_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X T : H →L[ℂ] H} (h : Commute X (star T * T)) (a : ℝ) :
    Commute X (HighPass.window T a) :=
  (h.symm.cfc_real (HighPass.cut a)).symm

namespace Trace.PacketSystem

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H} {T : EndSec L H}

/-- CFC membership follows from the actual commutant defining the algebra. -/
lemma window_mem (ht : T ∈ W.alg) (a : ℝ) : HighPass.window T a ∈ W.alg := by
  have hs := W.alg.mul_mem (adjoint_mem ht) ht
  rw [alg, Subring.mem_centralizer_iff] at hs ⊢
  intro X hx
  exact (HighPass.window_commute (T := T) (X := X) (hs X hx) a).eq

theorem row_compact (s : W.system.Seeds) (ht : T ∈ W.alg) (h : s.frame.RowBound T) :
    T ∈ s.frame.ideal.comp :=
  TraceFrame.compact_of_row_bound ht h (fun a _ ↦ window_mem ht a)

#print axioms row_compact
end Trace.PacketSystem
end KiwiLean.R403
