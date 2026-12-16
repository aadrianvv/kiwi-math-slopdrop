import KiwiLean.R403FrameHS

/-!
# R403 Part II: the two-sided trace ideal of a reciprocal Parseval frame

The ideal is generated additively by products of relative Hilbert–Schmidt
operators. Its real trace is the sum of the frame-vector diagonal entries.
The final lemma normalizes a factorized projection without assuming a
trace on all projections, or invoking a von Neumann dimension theorem.
-/

open Filter Set
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.TraceFrame

variable {ι F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : TraceFrame ι F H} {U V : H →L[ℂ] H}

local notation "adj" => ContinuousLinearMap.adjoint

def finite (D : TraceFrame ι F H) : AddSubgroup (H →L[ℂ] H) :=
  AddSubgroup.closure {T | ∃ U V, D.HS U ∧ D.HS V ∧ T = U * V}

lemma HS.mul (hu : D.HS U) (hv : D.HS V) : U * V ∈ D.finite :=
  AddSubgroup.subset_closure ⟨U, V, hu, hv, rfl⟩

lemma alg_of_finite (hu : U ∈ D.finite) : U ∈ D.alg := by
  apply (show D.finite ≤ D.alg.toAddSubgroup from ?_) hu
  apply (AddSubgroup.closure_le _).mpr
  rintro T ⟨A, B, ha, hb, rfl⟩
  exact D.alg.mul_mem ha.1 hb.1

lemma finite_left (hu : U ∈ D.alg) (hv : V ∈ D.finite) : U * V ∈ D.finite := by
  induction hv using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨A, B, ha, hb, rfl⟩ := ht
    rw [← mul_assoc]
    exact (ha.left hu).mul hb
  | zero => rw [mul_zero]; exact D.finite.zero_mem
  | add X Y _ _ hx hy => rw [mul_add]; exact D.finite.add_mem hx hy
  | neg X _ hx => rw [mul_neg]; exact D.finite.neg_mem hx

lemma finite_right (hu : U ∈ D.finite) (hv : V ∈ D.alg) : U * V ∈ D.finite := by
  induction hu using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨A, B, ha, hb, rfl⟩ := ht
    rw [mul_assoc]
    exact ha.mul (hb.right hv)
  | zero => rw [zero_mul]; exact D.finite.zero_mem
  | add X Y _ _ hx hy => rw [add_mul]; exact D.finite.add_mem hx hy
  | neg X _ hx => rw [neg_mul]; exact D.finite.neg_mem hx

lemma term_add (D : TraceFrame ι F H) (U V : H →L[ℂ] H) (i : ι) :
    D.term (U + V) i = D.term U i + D.term V i := by
  simp only [term, add_apply, inner_add_right, map_add]

lemma term_neg (D : TraceFrame ι F H) (U : H →L[ℂ] H) (i : ι) :
    D.term (-U) i = -D.term U i := by
  simp only [term, neg_apply, inner_neg_right, map_neg]

lemma summable_term (hu : U ∈ D.finite) : Summable (D.term U) := by
  induction hu using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨A, B, ha, hb, rfl⟩ := ht
    exact (ha.sum_mul hb).summable
  | zero =>
    have he : D.term 0 = fun _ ↦ 0 := by ext i; simp [term]
    rw [he]
    exact summable_zero
  | add X Y _ _ hx hy => exact (hx.add hy).congr (fun i ↦ (D.term_add _ _ i).symm)
  | neg X _ hx => exact hx.neg.congr (fun i ↦ (D.term_neg _ i).symm)

lemma trace_add (hu : U ∈ D.finite) (hv : V ∈ D.finite) :
    D.trace (U + V) = D.trace U + D.trace V := by
  unfold trace
  simp_rw [term_add]
  exact (summable_term hu).tsum_add (summable_term hv)

lemma trace_neg (D : TraceFrame ι F H) (U : H →L[ℂ] H) : D.trace (-U) = - D.trace U := by
  unfold trace
  simp_rw [term_neg]
  exact tsum_neg

lemma trace_sub (hu : U ∈ D.finite) (hv : V ∈ D.finite) :
    D.trace (U - V) = D.trace U - D.trace V := by
  rw [sub_eq_add_neg, trace_add hu (D.finite.neg_mem hv), trace_neg, sub_eq_add_neg]

lemma trace_cyclic (hu : U ∈ D.finite) (hv : V ∈ D.alg) : D.trace (U * V) = D.trace (V * U) := by
  induction hu using AddSubgroup.closure_induction with
  | mem T ht =>
    obtain ⟨A, B, ha, hb, rfl⟩ := ht
    rw [mul_assoc, ha.cyclic (hb.right hv), mul_assoc, ← mul_assoc V,
      ← (ha.left hv).cyclic hb]
  | zero => rw [zero_mul, mul_zero]
  | add X Y hX hY hx hy =>
    rw [add_mul, mul_add, trace_add (finite_right hX hv) (finite_right hY hv),
      trace_add (finite_left hv hX) (finite_left hv hY), hx, hy]
  | neg X _ hx => rw [neg_mul, mul_neg, trace_neg, trace_neg, hx]

def ideal (D : TraceFrame ι F H) : TracedIdeal (H →L[ℂ] H) where
  alg := D.alg
  closed := D.closed
  fin := D.finite
  incl := alg_of_finite
  left := finite_left
  right := finite_right
  tr := D.trace
  tr_sub := trace_sub
  cyc := trace_cyclic

/-- Suppose a projection P is AA* and a is the vacuum column of A.
Its relative trace is the squared norm of that column. -/
theorem projection_trace (D : TraceFrame ι F H) {P : H →L[ℂ] H}
    (hp : P ∈ D.alg) (proj : IsStarProjection P)
    {A : F →L[ℂ] H} (he : P = A ∘L adj A) {a : H}
    (hr : ∀ i, ‖adj A (D.x i)‖ = ‖adj (D.X i) a‖) :
    P ∈ D.ideal.fin ∧ D.ideal.tr P = ‖a‖ ^ 2 := by
  have ht (i : ι) : D.term P i = ‖adj (D.X i) a‖ ^ 2 := by
    rw [← hr i, term, he, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq]
  have hs : HasSum (D.term P) (‖a‖ ^ 2) := (D.parseval a).congr_fun ht
  have hhs : D.HS P := by
    refine ⟨hp, hs.summable.congr fun i ↦ ?_⟩
    rw [term, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, proj.isSelfAdjoint.star_eq,
      ← mul_apply_eq_comp, proj.isIdempotentElem.eq]
  exact ⟨proj.isIdempotentElem.eq ▸ hhs.mul hhs, hs.tsum_eq⟩

#print axioms ideal
#print axioms projection_trace

end KiwiLean.R403.TraceFrame
