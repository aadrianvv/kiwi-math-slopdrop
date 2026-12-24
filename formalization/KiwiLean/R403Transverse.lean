import KiwiLean.R403GramClosure
import KiwiLean.R403RowCompact

/-!
# R403 Part II §4: from a transverse column lift to relative compactness

The smaller base C represents the invariants of the full normal group.
The larger base B represents the invariants of the left-hand line.
The right-hand character projection P is transverse. We single out the
remaining lift: P applied to a C-column must be a B-column whose adjoint
on that same character is controlled by the original C-adjoint.

From this *single-column* hypothesis and the row-cost bound for V we
obtain compactness of Q V P, for Q a single factorized left-hand band.
In particular there is no assumption of a finite relative trace for Q.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

namespace ColumnSystem

variable {F G H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {B : ColumnSystem G H}
    {P Q V U : H →L[ℂ] H}

def TransverseLift (C : ColumnSystem F H) (B : ColumnSystem G H) (P : H →L[ℂ] H) : Prop :=
  ∀ {A a}, C.pair A a → ∃ A' : G →L[ℂ] H, B.pair A' (P a) ∧
    ∀ x, ‖adj A' (P x)‖ ≤ ‖adj A (P x)‖

lemma TransverseLift.row (h : C.TransverseLift B P) (s : C.Seeds)
    (hp : ‖P‖ ≤ 1) (hu : U ∈ C.alg) (hn : ‖U‖ ≤ 1) (t : Finset ℕ) :
    ∃ r : B.Row t, (∀ i : t, r.a i = P (U (s.frame.x i))) ∧
      r.cost ^ 2 ≤ √(∑ i ∈ t, ‖U (s.frame.x i)‖ ^ 2) := by
  choose A ha hb using fun i : t ↦ h (C.left hu (s.frame_pair i))
  let r : B.Row t := ⟨A, fun i ↦ P (U (s.frame.x i)), ha⟩
  refine ⟨r, fun _ ↦ rfl, ?_⟩
  rw [r.cost_sq, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_coe_sort t (fun i ↦ ‖U (s.frame.x i)‖ ^ 2)]
  apply Finset.sum_le_sum
  intro j _
  let v := U (s.frame.x j)
  let w := star U (P v)
  have hw : ‖w‖ ≤ ‖v‖ := by
    have hn' : ‖star U‖ ≤ 1 := by rwa [norm_star]
    exact ((star U).le_of_opNorm_le hn' _).trans (by simpa using P.le_of_opNorm_le hp v)
  calc
    _ ≤ ∑ i : t, ‖adj (s.frame.X i) w‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := hb i v
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.star_eq_adjoint] at hh
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ = ∑ i ∈ t, ‖adj (s.frame.X i) w‖ ^ 2 := Finset.sum_coe_sort t (fun i ↦ ‖adj (s.frame.X i) w‖ ^ 2)
    _ ≤ ‖w‖ ^ 2 := sum_le_hasSum t (fun _ _ ↦ sq_nonneg _) (s.frame.parseval w)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- The uniform square-root bound of §4, with all constants explicit. -/
theorem TransverseLift.row_bound (h : C.TransverseLift B P) (s : C.Seeds) (b : B.Seeds)
    (hp : ‖P‖ ≤ 1) {d : ℝ} (hv : B.Propagates V d)
    {A : G →L[ℂ] H} {a : H} (ha : B.pair A a) (hn : ‖A‖ ≤ 1)
    (hq : Q = A ∘L adj A) (hid : Q * Q = Q) (hqn : ‖Q‖ ≤ 1) :
    s.frame.RowBound (Q * V * P) := by
  refine ⟨‖a‖ * d ^ 2, by positivity, ?_⟩
  intro U hu hu' t
  obtain ⟨r,hr,hc⟩ := h.row s hp hu hu' t
  have hh := (hv.2 r).band b ha hn hq hid hqn
  rw [mul_pow, ← mul_assoc] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  rw [← Finset.sum_coe_sort t]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply, hr, mul_apply_eq_comp, le_refl]

#print axioms TransverseLift.row_bound
end ColumnSystem

namespace Trace.PacketSystem

variable {L F G H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H} {B : ColumnSystem G (Sections L H)} {P Q V : EndSec L H}

/-- Relative compactness (9) from the geometric input on one character
and the analytic estimate (8) on the middle operator. -/
theorem transverse_compact (s : W.system.Seeds) (b : B.Seeds)
    (h : W.system.TransverseLift B P) (hp : ‖P‖ ≤ 1) {d : ℝ} (hv : B.Propagates V d)
    {A : G →L[ℂ] Sections L H} {a : Sections L H} (ha : B.pair A a) (hn : ‖A‖ ≤ 1)
    (hq : Q = A ∘L adj A) (hid : Q * Q = Q) (hqn : ‖Q‖ ≤ 1)
    (ht : Q * V * P ∈ W.alg) : Q * V * P ∈ s.frame.ideal.comp :=
  row_compact s ht (h.row_bound s b hp hv ha hn hq hid hqn)

#print axioms transverse_compact

end Trace.PacketSystem
end KiwiLean.R403
