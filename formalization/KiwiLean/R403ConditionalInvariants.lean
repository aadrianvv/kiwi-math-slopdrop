import KiwiLean.R403NormalSupportSum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Conditional invariant-subspace identities for independent normal
directions in R403 Part II. This is on the concrete probability space. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E)

local notation "H" => Lp ℂ 2 μ

theorem mem_invariants_iff (x : H) :
    x ∈ normalSpace a t 0 ↔ ∀ i, a.koopman (t i) x = x := by
  rw [normalSpace_iff]
  simp only [normalWeight,inner_zero_right,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  constructor
  · intro h i
    apply Lp.ext
    filter_upwards [a.coe_koopman (t i) x,h i] with ω ho hx
    exact ho.trans hx
  · intro h i
    filter_upwards [a.coe_koopman (t i) x] with ω ho
    rw [h i] at ho
    exact ho.symm

theorem invariants_koopman_mem (x : H) (hx : x ∈ normalSpace a t 0) (y : E) :
    a.koopman y x ∈ normalSpace a t 0 := by
  apply (mem_invariants_iff a t _).mpr
  intro i
  rw [← a.koopman_add, add_comm, a.koopman_add, (mem_invariants_iff a t x).mp hx i]

noncomputable instance invariantComplete : CompleteSpace (normalSpace a t 0) :=
  (normalSpace_isClosed a t 0).completeSpace_coe

theorem invariants_commute_koopman (y : E) :
    Commute (a.koopman y) (normalSpace a t 0).starProjection := by
  ext x : 1
  change a.koopman y ((normalSpace a t 0).starProjection x) =
    (normalSpace a t 0).starProjection (a.koopman y x)
  symm
  apply (normalSpace a t 0).eq_starProjection_of_mem_of_inner_eq_zero
  · exact invariants_koopman_mem a t _ (Submodule.starProjection_apply_mem _ _) y
  · intro z hz
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,a.adjoint_koopman]
    exact (normalSpace a t 0).starProjection_inner_eq_zero x _ (invariants_koopman_mem a t z hz (-y))

theorem invariants_commute (s : J → E) :
    Commute (normalSpace a t 0).starProjection (normalSpace a s 0).starProjection := by
  ext x : 1
  change (normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x) =
    (normalSpace a s 0).starProjection ((normalSpace a t 0).starProjection x)
  symm
  apply (normalSpace a s 0).eq_starProjection_of_mem_of_inner_eq_zero
  · apply (mem_invariants_iff a s _).mpr
    intro j
    have e := congrArg (fun A : H →L[ℂ] H => A ((normalSpace a s 0).starProjection x))
      (invariants_commute_koopman a t (s j)).eq
    change a.koopman (s j) ((normalSpace a t 0).starProjection ((normalSpace a s 0).starProjection x)) =
      (normalSpace a t 0).starProjection (a.koopman (s j) ((normalSpace a s 0).starProjection x)) at e
    rw [e,(mem_invariants_iff a s _).mp (Submodule.starProjection_apply_mem _ _) j]
  · intro y hy
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    have hy' : (normalSpace a t 0).starProjection y ∈ normalSpace a s 0 := by
      apply (mem_invariants_iff a s _).mpr
      intro j
      have e := congrArg (fun A : H →L[ℂ] H => A y) (invariants_commute_koopman a t (s j)).eq
      change a.koopman (s j) ((normalSpace a t 0).starProjection y) =
        (normalSpace a t 0).starProjection (a.koopman (s j) y) at e
      rw [e,(mem_invariants_iff a s y).mp hy j]
    have hs : ((normalSpace a t 0).starProjection : H →L[ℂ] H).adjoint =
        (normalSpace a t 0).starProjection :=
      (isSelfAdjoint_starProjection _).star_eq
    rw [hs]
    exact (normalSpace a s 0).starProjection_inner_eq_zero x _ hy'

#print axioms invariants_commute

end KiwiLean.R403.Transfer.Action
