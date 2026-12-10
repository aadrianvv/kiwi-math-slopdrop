import KiwiLean.Nill.Wave1_1SimplexToric
import KiwiLean.Nill.Wave1_1FaceNumeratorMass
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

/-- Evaluate the local polynomial of a simplex with dilate-type face
masses. The empty-face summand is accounted for separately. -/
theorem simplex_local_eval_one {B : AffineBasis I ℝ E}
    [Fintype (exposedFaceSet (convexHull ℝ (range B)))]
    (A : Module.Basis K ℝ E) {m : ℝ}
    (hMass : ∀ S : Finset I, (ordinaryNumerator A (simplexFace B S)).eval 1 =
      if S.Nonempty then m^(S.card-1) else 1) :
    m * (actualLocalEhrhart A (convexHull ℝ (range B))).eval 1 =
      (m-1)^(Fintype.card I) + (-1:ℝ)^(Fintype.card I)*(m-1) := by
  classical
  let P := convexHull ℝ (range B)
  let e := simplexFaceEquiv B
  let r := Fintype.card I
  have hr : exposedFaceRank P = r := by
    have H := simplexFaceEquiv_rank B Finset.univ
    change exposedFaceRank (simplexFace B Finset.univ) = _ at H
    simpa [simplexFace,image_univ,r] using H
  have hRank (S : Finset I) : dualFaceRank P (e S) = r - S.card := by
    rw [dualFaceRank,hr,simplexFaceEquiv_rank]
  have hE : (actualLocalEhrhart A P).eval 1 =
      ∑ S : Finset I, (-1:ℝ)^(r-S.card)*(if S.Nonempty then m^(S.card-1) else 1) := by
    change (Polynomial.evalRingHom 1) (actualLocalEhrhart A P) = _
    rw [actualLocalEhrhart,map_sum]
    refine (Fintype.sum_equiv e _ _ ?_).symm
    intro S
    rw [map_mul,map_mul,map_pow,map_neg,map_one,simplex_toric_polynomial_one,map_one,mul_one,hRank]
    change _ = (-1:ℝ)^(r-S.card) * (ordinaryNumerator A (simplexFace B S)).eval 1
    rw [hMass]
  have hBin : (∑ S : Finset I, (-1:ℝ)^(r-S.card) * m^S.card) = (m-1)^r := by
    have H := Fintype.prod_add (fun _ : I => m) (fun _ => (-1:ℝ))
    simp [Finset.prod_const,Finset.card_compl,mul_comm,r,sub_eq_add_neg] at H ⊢
    exact H.symm
  rw [hE,Finset.mul_sum,← hBin]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset I)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset I))]
  have he : (∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
      m*((-1:ℝ)^(r-S.card)*(if S.Nonempty then m^(S.card-1) else 1))) =
      ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅, (-1:ℝ)^(r-S.card)*m^S.card := by
    apply Finset.sum_congr rfl
    intro S hS
    have hn := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hcard : 0 < S.card := Finset.card_pos.mpr hn
    rw [ite_eq_left hn,show S.card = S.card-1+1 by omega,pow_succ]
    have H : S.card - 1 + 1 - 1 = S.card - 1 := by omega
    rw [H]
    have H' : r - (S.card - 1 + 1) = r - S.card := by omega
    ring
  rw [he]
  simp
  ring

#print axioms simplex_local_eval_one
end KiwiLean.Wave1_1
