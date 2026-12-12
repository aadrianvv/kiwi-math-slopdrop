import AffinePolynomialSubstitution
import AffineEndpointWinner

namespace KiwiLean.P3a
open scoped BigOperators Classical

def IntAffine.subOffset {σ : Type*} (p q : IntAffine σ) (c : ℤ) : IntAffine σ where
  slope := fun j => p.slope j-q.slope j
  intercept := p.intercept-q.intercept-c

theorem IntAffine.eval_subOffset {σ : Type*} [Fintype σ]
    (p q : IntAffine σ) (c : ℤ) (x : σ→ℤ) :
    (p.subOffset q c).eval x = p.eval x-q.eval x-c := by
  simp only [IntAffine.subOffset,IntAffine.eval,sub_mul,Finset.sum_sub_distrib]
  ring

noncomputable def lowerWinnerGuards {σ ι : Type*} [LinearOrder ι]
    (I : Finset ι) (lo : ι→IntAffine σ) (i : ι) : Finset (IntAffine σ) :=
  I.image (fun j => (lo i).subOffset (lo j) (if j < i then 1 else 0))

noncomputable def upperWinnerGuards {σ ι : Type*} [LinearOrder ι]
    (I : Finset ι) (hi : ι→IntAffine σ) (i : ι) : Finset (IntAffine σ) :=
  I.image (fun j => (hi j).subOffset (hi i) (if j < i then 1 else 0))

theorem lower_winner_guards_sound {σ ι : Type*} [Fintype σ] [LinearOrder ι]
    (I : Finset ι) (lo : ι→IntAffine σ) (i : ι) (hi : i∈I) (x : σ→ℤ) :
    (∀ g∈lowerWinnerGuards I lo i,0≤g.eval x) ↔ maxEndpointWinner I (fun j => (lo j).eval x) i := by
  classical
  rw [lowerWinnerGuards,maxEndpointWinner]
  simp only [hi,true_and,Finset.forall_mem_image,IntAffine.eval_subOffset]
  constructor
  · intro H j hj
    have he := H hj
    by_cases h : j < i <;> simp only [h,ite_true,ite_false] at he ⊢ <;> omega
  · intro H j hj
    have he := H j hj
    by_cases h : j < i <;> simp only [h,ite_true,ite_false] at he ⊢ <;> omega

theorem upper_winner_guards_sound {σ ι : Type*} [Fintype σ] [LinearOrder ι]
    (I : Finset ι) (hi : ι→IntAffine σ) (i : ι) (hI : i∈I) (x : σ→ℤ) :
    (∀ g∈upperWinnerGuards I hi i,0≤g.eval x) ↔ maxEndpointWinner I (fun j => -(hi j).eval x) i := by
  classical
  rw [upperWinnerGuards,maxEndpointWinner]
  simp only [hI,true_and,Finset.forall_mem_image,IntAffine.eval_subOffset]
  constructor
  · intro H j hj
    have he := H hj
    by_cases h : j < i <;> simp only [h,ite_true,ite_false] at he ⊢ <;> omega
  · intro H j hj
    have he := H j hj
    by_cases h : j < i <;> simp only [h,ite_true,ite_false] at he ⊢ <;> omega

noncomputable def affineEndpointPiece {σ ι κ : Type*} [Fintype σ] [LinearOrder ι] [LinearOrder κ]
    (I : Finset ι) (J : Finset κ) (G : Finset (IntAffine σ))
    (lo : ι→IntAffine σ) (hi : κ→IntAffine σ)
    (P : Polynomial (MvPolynomial σ ℚ)) (i : ι) (j : κ) : AffinePolyPiece σ where
  guards := lowerWinnerGuards I lo i ∪ upperWinnerGuards J hi j ∪ G ∪ {((hi j).subOffset (lo i) 0)}
  value := rayParametricSum P (lo i).toPoly (hi j).toPoly

theorem affineEndpointPiece_guards_iff {σ ι κ : Type*} [Fintype σ] [LinearOrder ι] [LinearOrder κ]
    (I : Finset ι) (J : Finset κ) (G : Finset (IntAffine σ))
    (lo : ι→IntAffine σ) (hi : κ→IntAffine σ)
    (P : Polynomial (MvPolynomial σ ℚ)) (i : ι) (j : κ) (hiI : i∈I) (hjJ : j∈J)
    (x : σ→ℤ) :
    (∀ g∈(affineEndpointPiece I J G lo hi P i j).guards,0≤g.eval x) ↔
      (maxEndpointWinner I (fun l => (lo l).eval x) i ∧
        maxEndpointWinner J (fun l => -(hi l).eval x) j) ∧
        (∀ g∈G,0≤g.eval x) ∧ (lo i).eval x≤(hi j).eval x := by
  classical
  simp only [affineEndpointPiece,Finset.forall_mem_union,Finset.mem_singleton,forall_eq,
    lower_winner_guards_sound I lo i hiI x,upper_winner_guards_sound J hi j hjJ x,
    IntAffine.eval_subOffset,sub_zero,sub_nonneg, and_assoc]

#print axioms affineEndpointPiece_guards_iff
end KiwiLean.P3a
