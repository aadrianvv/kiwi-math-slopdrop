import KiwiLean.R403ColumnTrace

/-!
# R403 Part II §3: the row-size independent Gram bounds

The matrix entries of the conditional Gram matrix are adjoint columns.
Reciprocity and the frame diagonal formula turn the off-diagonal estimate
into ordinary scalar Cauchy–Schwarz. This is the bounded-column case;
no claim about arbitrary L² rows is made here.
-/

open Filter Set Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U V : H →L[ℂ] H}

namespace TraceFrame.HS
variable {D : TraceFrame ℕ F H}

lemma mass_left (hu : D.HS U) (hv : V ∈ D.alg) :
    D.mass (V * U) ≤ ‖V‖ ^ 2 * D.mass U := by
  unfold mass
  rw [← tsum_mul_left]
  refine (hu.left hv).2.tsum_le_tsum (fun i ↦ ?_) (hu.2.mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm _) _

lemma mass_right (hu : D.HS U) (hv : V ∈ D.alg) :
    D.mass (U * V) ≤ ‖V‖ ^ 2 * D.mass U := by
  rw [← (hu.right hv).mass_star, star_mul, ← hu.mass_star]
  simpa only [norm_star] using hu.adjoint.mass_left (D.adj_mem hv)

end TraceFrame.HS

namespace ColumnSystem.Row

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : C.Row ι) (q : C.Row κ)

def cost : ℝ := √‖r.gram r‖

lemma cost_sq : r.cost ^ 2 = ‖r.gram r‖ := Real.sq_sqrt (norm_nonneg _)

lemma cost_nonneg : 0 ≤ r.cost := Real.sqrt_nonneg _

lemma sqOp_hs (s : C.Seeds) : s.frame.HS r.sqOp :=
  ⟨r.sqOp_mem, (r.sqOp_mass s).summable⟩

/-- Matrix Gram Cauchy–Schwarz (6). The constant does not depend on either
of the two row lengths, which need not agree. -/
theorem mixed (s : C.Seeds) : ‖r.gram q‖ ≤ r.cost * q.cost := by
  have ht := le_of_tendsto_of_tendsto ((r.gram_mass q s).tendsto_sum_nat)
    ((r.sqOp_mass s).tendsto_sum_nat.sqrt.mul (q.sqOp_mass s).tendsto_sum_nat.sqrt)
    (Eventually.of_forall fun n ↦
      show ∑ i ∈ Finset.range n, s.frame.term (r.sqOp * q.sqOp) i ≤ _ from by
        refine (Finset.sum_le_sum (fun i _ ↦ ?_)).trans
          (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
            (fun i ↦ ‖r.sqOp (s.frame.x i)‖) (fun i ↦ ‖q.sqOp (s.frame.x i)‖))
        rw [TraceFrame.term, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, r.sqOp_star]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg r.cost_nonneg q.cost_nonneg)).mp
  rw [mul_pow, r.cost_sq, q.cost_sq]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using ht

def left (hu : U ∈ C.alg) : C.Row ι where
  A i := U ∘L r.A i
  a i := U (r.a i)
  pair i := C.left hu (r.pair i)

lemma sqOp_left (hu : U ∈ C.alg) :
    (r.left hu).sqOp = U * r.sqOp * star U := by
  simp only [sqOp, left, ContinuousLinearMap.adjoint_comp, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Left multiplier bound. -/
theorem cost_left (s : C.Seeds) (hu : U ∈ C.alg) :
    (r.left hu).cost ≤ ‖U‖ * r.cost := by
  have hs := r.sqOp_hs s
  have hh := (hs.left hu).mass_right (C.adj_mem hu)
  have he := hh.trans (mul_le_mul_of_nonneg_left (hs.mass_left hu) (sq_nonneg _))
  rw [norm_star, ← r.sqOp_left hu] at he
  change (∑' n, ‖(r.left hu).sqOp (s.frame.x n)‖ ^ 2) ≤
    ‖U‖ ^ 2 * (‖U‖ ^ 2 * ∑' n, ‖r.sqOp (s.frame.x n)‖ ^ 2) at he
  rw [((r.left hu).sqOp_mass s).tsum_eq, (r.sqOp_mass s).tsum_eq] at he
  apply (sq_le_sq₀ (r.left hu).cost_nonneg (mul_nonneg (norm_nonneg _) r.cost_nonneg)).mp
  rw [cost_sq, mul_pow, cost_sq]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, sq (‖U‖ ^ 2), mul_assoc]
  exact he

omit [Fintype κ] in
lemma add_bound (s : C.Seeds) (r' r'' : C.Row ι)
    (hA : ∀ i, r''.A i = r.A i + r'.A i) (ha : ∀ i, r''.a i = r.a i + r'.a i) :
    r''.cost ≤ r.cost + r'.cost := by
  apply (sq_le_sq₀ r''.cost_nonneg (add_nonneg r.cost_nonneg r'.cost_nonneg)).mp
  have he : r''.gram r'' =
      (r.gram r + r.gram r') + (r'.gram r + r'.gram r') := by
    ext z
    change adj (r''.A z.1) (r''.a z.2) = _
    rw [hA, map_add, ha, add_apply, map_add, map_add]
    rfl
  rw [cost_sq, he]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _) |>.trans ?_)
  nlinarith only [r.mixed r' s, r'.mixed r s, r.cost_sq, r'.cost_sq]

/-- Row energy in a single factorized band. The factor AA* need not have
finite trace in any larger algebra acting on H. -/
theorem band_estimate (s : C.Seeds) {A : F →L[ℂ] H} {a : H}
    (ha : C.pair A a) (hn : ‖A‖ ≤ 1) (hf : ∀ i, A (adj A (r.a i)) = r.a i) :
    ∑ i, ‖r.a i‖ ^ 2 ≤ ‖a‖ * r.cost ^ 2 := by
  let p : C.Row Unit := ⟨fun _ ↦ A, fun _ ↦ a, fun _ ↦ ha⟩
  have he : ‖p.gram r‖ ^ 2 = ∑ i, ‖r.a i‖ ^ 2 := by
    rw [gram_sq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sqOp, p, Fintype.sum_unique, ContinuousLinearMap.comp_apply, hf,
      inner_self_eq_norm_sq]
  have hp : p.cost ^ 2 ≤ ‖a‖ := by
    rw [cost_sq, PiLp.norm_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    change √(‖adj A a‖ ^ 2) ≤ ‖a‖
    rw [Real.sqrt_sq (norm_nonneg _)]
    have hb : ‖adj A‖ ≤ 1 := by simpa using hn
    simpa only [one_mul] using (adj A).le_of_opNorm_le hb a
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (p.mixed r s) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

#print axioms mixed
#print axioms cost_left
#print axioms add_bound
#print axioms band_estimate

end ColumnSystem.Row
end KiwiLean.R403
