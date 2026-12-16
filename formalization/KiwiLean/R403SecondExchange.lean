import KiwiLean.R403TraceDefect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# R403 Part II §6: comparison of the two corner exchanges

The two triples satisfy (10). The changes of the two face projections
are traceable by (11). The only transverse input needed is (9) on a
specific sequence of monomials, not on all polynomials and not on any
completed algebra. Use the actual corner isomorphisms from Part I
instead of polar factors. This proves (13) algebraically.
-/

open scoped Ring
noncomputable section
namespace KiwiLean.R403

variable {R : Type*} [CStarAlgebra R] {I : TracedIdeal R}

/-- One side of the second crossing. These are the individual
projection and norm conditions of (10), in the ambient trace algebra. -/
structure Crossing (I : TracedIdeal R) (M C A D : R) : Prop where
  memM : M ∈ I.alg
  memC : C ∈ I.alg
  memA : A ∈ I.alg
  memD : D ∈ I.alg
  projM : IsStarProjection M
  projC : IsStarProjection C
  projA : IsStarProjection A
  projD : IsStarProjection D
  ca : C * A = 0
  cd : C * D = 0
  nearA : ‖C + A - M‖ < 1
  nearD : ‖C + D - M‖ < 1

namespace Crossing
variable {M C A D C' A' D' : R}

lemma swap (p : Crossing I M C A D) : Crossing I M C D A :=
  ⟨p.memM, p.memC, p.memD, p.memA, p.projM, p.projC, p.projD, p.projA,
    p.cd, p.ca, p.nearD, p.nearA⟩

lemma inverse (p : Crossing I M C A D) :
    corner C D A M * corner C A D M = A :=
  corner_inverse p.projC p.projA p.projD p.projM p.ca p.cd p.nearA p.nearD

lemma supported (p : Crossing I M C A D) :
    corner C A D M * A = corner C A D M := by
  unfold corner
  rw [mul_assoc, p.projA.isIdempotentElem.eq]

lemma norm_lt (p : Crossing I M C A D) : ‖M - (C + D)‖ < 1 := by
  rw [norm_sub_rev]
  exact p.nearD

lemma resolvent_mem (p : Crossing I M C A D) : (1 - (M - (C + D)))⁻¹ʳ ∈ I.alg :=
  I.inverse_mem (I.alg.sub_mem p.memM (I.alg.add_mem p.memC p.memD)) p.norm_lt

lemma corner_eq (p : Crossing I M C A D) :
    corner C A D M = D * (1 - (M - (C + D)))⁻¹ʳ * M * A := by
  have h : D * C = 0 := by
    simpa only [star_mul, p.projC.isSelfAdjoint.star_eq, p.projD.isSelfAdjoint.star_eq,
      star_zero] using congrArg star p.cd
  unfold corner transfer
  rw [← mul_assoc D, ← mul_assoc D, mul_add, h, zero_add, p.projD.isIdempotentElem.eq]

lemma mem (p : Crossing I M C A D) : corner C A D M ∈ I.alg := by
  rw [p.corner_eq]
  exact I.alg.mul_mem (I.alg.mul_mem (I.alg.mul_mem p.memD p.resolvent_mem) p.memM) p.memA

/-- Transverse compactness is used only on the left of the common-part
jump and only on powers of the positive-side Neumann parameter. -/
theorem corner_difference (p : Crossing I M C A D) (q : Crossing I M C' A' D')
    (ha : A - A' ∈ I.fin) (hd : D - D' ∈ I.fin)
    (ht : ∀ n : ℕ, D * (M - (C + D)) ^ n * (C - C') ∈ I.comp) :
    corner C A D M - corner C' A' D' M ∈ I.comp := by
  let L := 1 - (M - (C + D))
  let L' := 1 - (M - (C' + D'))
  have hl : L⁻¹ʳ * L = 1 := Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one p.norm_lt)
  have hr : L' * L'⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one q.norm_lt)
  have he : D * L⁻¹ʳ * (C - C') + D * L⁻¹ʳ * (D - D') = D * L⁻¹ʳ * (L - L') := by
    rw [← mul_add, show C - C' + (D - D') = L - L' by dsimp [L, L']; abel]
  have hrz : D * L⁻¹ʳ - D' * L'⁻¹ʳ ∈ I.comp := by
    have hc := I.comp_resolvent p.norm_lt ht
    have hh := I.to_comp (I.left (I.alg.mul_mem p.memD p.resolvent_mem) hd)
    have hdiff := I.comp.sub_mem (I.to_comp (I.right hd q.resolvent_mem))
      (I.comp_right (I.comp.add_mem hc hh) q.resolvent_mem)
    change (D - D') * L'⁻¹ʳ - (D * L⁻¹ʳ * (C - C') +
      D * L⁻¹ʳ * (D - D')) * L'⁻¹ʳ ∈ I.comp at hdiff
    rw [he, mul_sub, sub_mul, sub_mul, mul_assoc D L⁻¹ʳ, hl, mul_one, mul_assoc _ L', hr,
      mul_one] at hdiff
    convert hdiff using 1
    abel
  rw [p.corner_eq, q.corner_eq]
  have h₁ := I.comp_right (I.comp_right hrz p.memM) q.memA
  have h₂ := I.to_comp (I.left (I.alg.mul_mem
    (I.alg.mul_mem p.memD p.resolvent_mem) p.memM) ha)
  convert I.comp.add_mem h₁ h₂ using 1
  dsimp only [L, L']
  noncomm_ring

#print axioms corner_difference

end Crossing
end KiwiLean.R403
