import KiwiLean.R403TraceDefect
import Mathlib.Tactic.Linarith

/-!
# R403 Part II: the Hilbert–Schmidt comparison from Parseval columns

The column maps Xᵢ : F → H resolve the identity in the Parseval sense.
Their vacuum vectors xᵢ ∈ H obey a reciprocity identity of the kind
proved in Part I by the twisted Plancherel argument. Summing the identity
twice gives a relative Hilbert–Schmidt norm without a dimension theorem
or a commutant theorem for Hilbert modules.
-/

open Filter Set
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

structure TraceFrame (ι F H : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  alg : Subring (H →L[ℂ] H)
  closed : IsClosed (alg : Set (H →L[ℂ] H))
  adj_mem : ∀ {T}, T ∈ alg → star T ∈ alg
  X : ι → F →L[ℂ] H
  x : ι → H
  parseval : ∀ u : H, HasSum (fun i ↦ ‖adj (X i) u‖ ^ 2) (‖u‖ ^ 2)
  reciprocity : ∀ {T}, T ∈ alg → ∀ i j, ‖adj (X j) (T (x i))‖ =
    ‖adj (X i) (star T (x j))‖

namespace TraceFrame

variable {ι F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : TraceFrame ι F H} {U V : H →L[ℂ] H}

def HS (D : TraceFrame ι F H) (T : H →L[ℂ] H) : Prop :=
  T ∈ D.alg ∧ Summable (fun i ↦ ‖T (D.x i)‖ ^ 2)

def mass (D : TraceFrame ι F H) (T : H →L[ℂ] H) : ℝ := ∑' i, ‖T (D.x i)‖ ^ 2

def term (D : TraceFrame ι F H) (T : H →L[ℂ] H) (i : ι) : ℝ :=
  RCLike.re ⟪D.x i, T (D.x i)⟫

def trace (D : TraceFrame ι F H) (T : H →L[ℂ] H) : ℝ := ∑' i, D.term T i

private lemma swap_sum {I J : Type*} (f : I × J → ℝ) (hp : 0 ≤ f)
    {g : I → ℝ} {k : J → ℝ}
    (hg : ∀ i, HasSum (fun j ↦ f (i,j)) (g i))
    (hk : ∀ j, HasSum (fun i ↦ f (i,j)) (k j))
    (hs : Summable g) : HasSum k (∑' i, g i) := by
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun i ↦ (hg i).summable, ?_⟩
    simp_rw [fun i ↦ (hg i).tsum_eq]
    exact hs
  have he : ∑' z, f z = ∑' i, g i := by
    rw [hf.tsum_prod]
    simp_rw [fun i ↦ (hg i).tsum_eq]
  have h : HasSum (fun z : J × I ↦ f z.swap) (∑' i, g i) := by
    rw [← he]
    exact (Equiv.prodComm J I).hasSum_iff.mpr hf.hasSum
  exact h.prod_fiberwise hk

namespace HS

lemma adjoint_mass (hu : D.HS U) :
    HasSum (fun j ↦ ‖star U (D.x j)‖ ^ 2) (D.mass U) := by
  let f (z : ι × ι) := ‖adj (D.X z.2) (U (D.x z.1))‖ ^ 2
  have he (i : ι) : HasSum (fun j ↦ f (i,j)) (‖U (D.x i)‖ ^ 2) := D.parseval (U (D.x i))
  have he' (j : ι) : HasSum (fun i ↦ f (i,j)) (‖star U (D.x j)‖ ^ 2) := by
    simp only [f, D.reciprocity hu.1]
    exact D.parseval (star U (D.x j))
  exact swap_sum f (fun _ ↦ sq_nonneg _) he he' hu.2

lemma adjoint (hu : D.HS U) : D.HS (star U) := ⟨D.adj_mem hu.1, hu.adjoint_mass.summable⟩

lemma mass_star (hu : D.HS U) : D.mass (star U) = D.mass U := hu.adjoint_mass.tsum_eq

lemma left (hu : D.HS U) (hv : V ∈ D.alg) : D.HS (V * U) := by
  refine ⟨D.alg.mul_mem hv hu.1, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ ?_) (hu.2.mul_left (‖V‖ ^ 2))⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm _) _

lemma right (hu : D.HS U) (hv : V ∈ D.alg) : D.HS (U * V) := by
  simpa only [star_mul, star_star] using (hu.adjoint.left (D.adj_mem hv)).adjoint

lemma add (hu : D.HS U) (hv : D.HS V) : D.HS (U + V) := by
  refine ⟨D.alg.add_mem hu.1 hv.1, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ ?_) ((hu.2.add hv.2).mul_left 2)⟩
  rw [add_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U (D.x i)) (V (D.x i))) 2
  nlinarith only [h, sq_nonneg (‖U (D.x i)‖ - ‖V (D.x i)‖)]

/-- Polarize the two squared norms; this also proves absolute summability
of the scalar trace series for a product of two relative HS operators. -/
lemma sum_mul (hu : D.HS U) (hv : D.HS V) :
    HasSum (D.term (U * V)) ((D.mass (star U + V) - D.mass U - D.mass V) / 2) := by
  have h := (((hu.adjoint.add hv).2.hasSum.sub hu.adjoint_mass).sub hv.2.hasSum).div_const 2
  refine h.congr_fun ?_
  intro i
  simp only [add_apply, norm_add_sq (𝕜 := ℂ),
    term, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    mul_apply_eq_comp]
  ring

lemma cyclic (hu : D.HS U) (hv : D.HS V) : D.trace (U * V) = D.trace (V * U) := by
  unfold trace
  have he := (hu.adjoint.add hv).mass_star
  rw [star_add, star_star, add_comm U] at he
  rw [(hu.sum_mul hv).tsum_eq, (hv.sum_mul hu).tsum_eq, he]
  ring

#print axioms adjoint_mass
#print axioms cyclic

end HS
end TraceFrame
end KiwiLean.R403
