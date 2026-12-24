import KiwiLean.R403SecondExchange

/-!
# R403 Part II §6: the signed jump identity

Use the corner isomorphism S on each side and its inverse W. The operator
W₊S₋ + (1−A₊)(1−A₋) is identity modulo compact operators. Composing with
the analogous reverse operator gives explicit traceable defects.
-/

noncomputable section
namespace KiwiLean.R403

variable {R : Type*} [CStarAlgebra R] {I : TracedIdeal R}

namespace TracedIdeal

lemma tr_sandwich (I : TracedIdeal R) {x y z : R}
    (hx : x ∈ I.alg) (hy : y ∈ I.fin) (hz : z ∈ I.alg) :
    I.tr (x * y * z) = I.tr (y * (z * x)) := by
  rw [mul_assoc, ← I.cyc (I.right hy hz) hx, mul_assoc]

lemma tr_projected_difference (I : TracedIdeal R) {x y : R}
    (hx : x ∈ I.alg) (hy : y ∈ I.alg) (px : x * x = x) (py : y * y = y)
    (hc : Commute x y) (hd : x - y ∈ I.fin) :
    I.tr ((x - y) * x) - I.tr ((y - x) * y) = I.tr (x - y) := by
  have hd' : y - x ∈ I.fin := neg_sub x y ▸ I.fin.neg_mem hd
  rw [← I.tr_sub (I.right hd hx) (I.right hd' hy),
    sub_mul, sub_mul, px, py, hc.eq, sub_sub_sub_cancel_right]

end TracedIdeal

namespace Crossing
variable {M C A D C' A' D' : R}

/-- Transfer through the D summands; use the identity away from A. -/
def compare (M C A D C' A' D' : R) : R :=
  corner C D A M * corner C' A' D' M + (1 - A) * (1 - A')

lemma compare_mem (p : Crossing I M C A D) (q : Crossing I M C' A' D') :
    compare M C A D C' A' D' ∈ I.alg :=
  I.alg.add_mem (I.alg.mul_mem p.swap.mem q.mem)
    (I.alg.mul_mem (I.alg.sub_mem I.alg.one_mem p.memA) (I.alg.sub_mem I.alg.one_mem q.memA))

lemma comp_compare (p : Crossing I M C A D) (q : Crossing I M C' A' D')
    (ha : A - A' ∈ I.fin) (hd : D - D' ∈ I.fin)
    (ht : ∀ n : ℕ, D * (M - (C + D)) ^ n * (C - C') ∈ I.comp) :
    compare M C A D C' A' D' - 1 ∈ I.comp := by
  have h₁ := I.to_comp (I.left (I.alg.sub_mem I.alg.one_mem p.memA) ha)
  have h₂ := I.comp_left p.swap.mem (p.corner_difference q ha hd ht)
  convert I.comp.sub_mem h₁ h₂ using 1
  unfold compare
  rw [mul_sub (corner C D A M), p.inverse]
  rw [mul_sub (1 - A) A, sub_mul 1 A A, p.projA.isIdempotentElem.eq]
  noncomm_ring

private lemma idemp_compl {x : R} (h : x * x = x) : (1 - x) * (1 - x) = 1 - x := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]

/-- No partial-isometry formula is used: S and W are mutually inverse
on their corner spaces but are not required to be adjoints. -/
lemma compare_defect (p : Crossing I M C A D) (q : Crossing I M C' A' D') :
    1 - compare M C A D C' A' D' * compare M C' A' D' C A D =
      corner C D A M * (D - D') * corner C A D M +
      (1 - A) * (A' - A) * (1 - A) := by
  have h₁ : corner C' A' D' M * (1 - A') = 0 := by
    rw [mul_sub, mul_one, q.supported, sub_self]
  have h₂ : (1 - A') * corner C' D' A' M = 0 := by
    rw [sub_mul, one_mul, corner_left q.projA, sub_self]
  have h₃ : corner C D A M * corner C' A' D' M *
      (corner C' D' A' M * corner C A D M) = corner C D A M * D' * corner C A D M := by
    rw [← mul_assoc, mul_assoc _ (corner C' A' D' M), q.swap.inverse]
  have h₄ : (1 - A) * (1 - A') * ((1 - A') * (1 - A)) =
      (1 - A) - (1 - A) * (A' - A) * (1 - A) := by
    have e : A' - A = (1 - A) - (1 - A') := by abel
    rw [← mul_assoc, mul_assoc _ (1 - A') (1 - A'), idemp_compl q.projA.isIdempotentElem.eq,
      e, mul_sub (1 - A) (1 - A), idemp_compl p.projA.isIdempotentElem.eq,
      sub_mul (1 - A) _ (1 - A), idemp_compl p.projA.isIdempotentElem.eq, sub_sub_cancel]
  unfold compare
  rw [add_mul, mul_add, mul_add, h₃, h₄,
    ← mul_assoc _ (1 - A') (1 - A), mul_assoc _ (corner C' A' D' M), h₁, mul_zero,
    zero_mul, add_zero, ← mul_assoc _ (corner C' D' A' M), mul_assoc _ (1 - A'), h₂,
    mul_zero, zero_mul, zero_add, mul_sub (corner C D A M), sub_mul _ _ (corner C A D M),
    p.swap.supported, p.inverse]
  abel

lemma trace_defect (p : Crossing I M C A D) (q : Crossing I M C' A' D')
    (ha : A - A' ∈ I.fin) (hd : D - D' ∈ I.fin) :
    let E := 1 - compare M C A D C' A' D' * compare M C' A' D' C A D
    E ∈ I.fin ∧ I.tr E = I.tr ((D - D') * D) + I.tr ((A' - A) * (1 - A)) := by
  have ha' : A' - A ∈ I.fin := neg_sub A A' ▸ I.fin.neg_mem ha
  have hc := I.alg.sub_mem I.alg.one_mem p.memA
  have h₁ := I.right (I.left p.swap.mem hd) p.mem
  have h₂ := I.right (I.left hc ha') hc
  dsimp only
  rw [p.compare_defect q]
  refine ⟨I.fin.add_mem h₁ h₂, ?_⟩
  rw [I.tr_add h₁ h₂, I.tr_sandwich p.swap.mem hd p.mem, p.swap.inverse,
    I.tr_sandwich hc ha' hc, idemp_compl p.projA.isIdempotentElem.eq]

/-- Equation (13). Hypotheses are (10), finite changes in the face
cutoffs, and (9) on the single monomial family displayed below.
No relative Fredholm or polar-comparison hypothesis is required. -/
theorem signed_jump (p : Crossing I M C A D) (q : Crossing I M C' A' D')
    (hAA : Commute A A') (hDD : Commute D D')
    (ha : A - A' ∈ I.fin) (hd : D - D' ∈ I.fin)
    (ht : ∀ n : ℕ, D * (M - (C + D)) ^ n * (C - C') ∈ I.comp) :
    I.tr (A - A') = I.tr (D - D') := by
  have ha' : A' - A ∈ I.fin := neg_sub A A' ▸ I.fin.neg_mem ha
  have hd' : D' - D ∈ I.fin := neg_sub D D' ▸ I.fin.neg_mem hd
  obtain ⟨hf, ef⟩ := p.trace_defect q ha hd
  obtain ⟨he, ee⟩ := q.trace_defect p ha' hd'
  have e := I.defect_balance (p.compare_mem q) (q.compare_mem p) (p.comp_compare q ha hd ht) he hf
  rw [ee, ef] at e
  have h := I.tr_projected_difference p.memD q.memD p.projD.isIdempotentElem.eq
    q.projD.isIdempotentElem.eq hDD hd
  have hcc : Commute (1 - A') (1 - A) := by
    rw [Commute, SemiconjBy, sub_mul, mul_sub A', sub_mul 1 A, mul_sub A 1 A',
      mul_one, mul_one, one_mul, one_mul, hAA.eq]
    abel
  have hca : (1 - A') - (1 - A) = A - A' := by abel
  have hca' : (1 - A) - (1 - A') = A' - A := by abel
  have h' := I.tr_projected_difference (I.alg.sub_mem I.alg.one_mem q.memA)
    (I.alg.sub_mem I.alg.one_mem p.memA) (idemp_compl q.projA.isIdempotentElem.eq)
    (idemp_compl p.projA.isIdempotentElem.eq) hcc (hca.symm ▸ ha)
  rw [hca, hca'] at h'
  linarith only [e, h, h']

#print axioms signed_jump
end Crossing
end KiwiLean.R403
