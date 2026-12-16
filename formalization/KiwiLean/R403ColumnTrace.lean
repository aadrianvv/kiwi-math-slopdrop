import KiwiLean.R403RelativeTrace

/-!
# R403 Part II §3: tracing an operator against one bounded column

Polarization of the reciprocity formula gives the scalar trace identity
for TAA*. Summing over the columns of a finite row then recovers exactly
the matrix Gram Hilbert norm, with no row-size factor.
-/

open Filter Set Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.ColumnSystem

local notation "adj" => ContinuousLinearMap.adjoint

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U : H →L[ℂ] H} {A : F →L[ℂ] H} {a : H}

namespace Seeds
variable (s : C.Seeds)

lemma column_sum (ha : C.pair A a) :
    HasSum (fun n ↦ ‖adj A (s.frame.x n)‖ ^ 2) (‖a‖ ^ 2) := by
  refine (s.frame.parseval a).congr_fun fun n ↦ ?_
  rw [C.swap ha (s.frame_pair n)]

lemma column_op_sum (ha : C.pair A a) (hu : U ∈ C.alg) :
    HasSum (fun n ↦ ‖adj A (star U (s.frame.x n))‖ ^ 2) (‖U a‖ ^ 2) := by
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint] using s.column_sum (C.left hu ha)

/-- For a column A with vacuum vector a, the trace of UAA* is ⟪a,Ua⟫.
Use the real part because the ordered argument only needs real traces. -/
lemma diagonal (ha : C.pair A a) (hu : U ∈ C.alg) :
    HasSum (s.frame.term (U * (A ∘L adj A))) (RCLike.re ⟪a, U a⟫) := by
  have hs := (((s.column_op_sum ha (C.alg.add_mem C.alg.one_mem hu)).sub
    (s.column_sum ha)).sub (s.column_op_sum ha hu)).div_const 2
  rw [add_apply, one_apply_eq_self, norm_add_sq (𝕜 := ℂ),
    show (‖a‖ ^ 2 + 2 * RCLike.re ⟪a, U a⟫ + ‖U a‖ ^ 2 - ‖a‖ ^ 2 - ‖U a‖ ^ 2) / 2 =
      RCLike.re ⟪a, U a⟫ by ring] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [TraceFrame.term, star_add, star_one, add_apply, one_apply_eq_self, map_add,
    norm_add_sq (𝕜 := ℂ), mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_re_symm]
  ring

end Seeds

/-- Bounded columns for a single base algebra. -/
structure Row (C : ColumnSystem F H) (ι : Type*) where
  A : ι → F →L[ℂ] H
  a : ι → H
  pair : ∀ i, C.pair (A i) (a i)

namespace Row

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : C.Row ι) (q : C.Row κ)

def sqOp : H →L[ℂ] H := ∑ i, r.A i ∘L adj (r.A i)

lemma sqOp_mem : r.sqOp ∈ C.alg := C.alg.sum_mem fun i _ ↦ C.square (r.pair i)

lemma sqOp_star : star r.sqOp = r.sqOp := by
  simp only [sqOp, star_sum, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

def gram : PiLp 2 (fun _ : ι × κ ↦ F) := WithLp.toLp 2 (fun z ↦ adj (r.A z.1) (q.a z.2))

lemma gram_sq : ‖r.gram q‖ ^ 2 = ∑ j, RCLike.re ⟪q.a j, r.sqOp (q.a j)⟫ := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sqOp, sum_apply, inner_sum, map_sum, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ContinuousLinearMap.adjoint_inner_left (r.A i), inner_self_eq_norm_sq]
  rfl

lemma gram_mass (s : C.Seeds) :
    HasSum (s.frame.term (r.sqOp * q.sqOp)) (‖r.gram q‖ ^ 2) := by
  rw [gram_sq]
  have h := hasSum_sum (s := Finset.univ) (fun j _ ↦ s.diagonal (q.pair j) r.sqOp_mem)
  refine h.congr_fun fun n ↦ ?_
  simp only [TraceFrame.term, mul_apply_eq_comp, sqOp, sum_apply, inner_sum, map_sum]

lemma sqOp_mass (s : C.Seeds) :
    HasSum (fun n ↦ ‖r.sqOp (s.frame.x n)‖ ^ 2) (‖r.gram r‖ ^ 2) := by
  refine (r.gram_mass r s).congr_fun fun n ↦ ?_
  rw [TraceFrame.term, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, r.sqOp_star, inner_self_eq_norm_sq]

#print axioms gram_mass
#print axioms sqOp_mass

end Row
end KiwiLean.R403.ColumnSystem
