import KiwiLean.R404.Dec24NolinSquareDualWindow
import KiwiLean.R404.Dec24NolinStripsFromFiniteRSW
import KiwiLean.R404.Dec24NolinFiniteSize

/-! A common *finite* source interface for Nolin (2008), Theorem 2
(p. 12), supplies (3.4) and (7.23). RSW's two quoted properties
(positive at positive inputs, limit one at one) suffice. No all-scale
decay, characteristic-length equivalence, or near-critical rectangle
convergence is posited. We deliberately select a small admissible
threshold as in the direct argument before Corollary 35. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory

structure FiniteBernoulliRSW : Prop where
  positive : ∀k:ℕ,2≤k→∀δ:ℝ,0<δ→δ<1→∃q:ℝ,0<q ∧
    ∀(p:Bias)(n:ℕ),2≤n→δ≤(siteLaw p).real (relaxedHorizontal 0 0 n n) →
      q≤(siteLaw p).real (relaxedHorizontal 0 0 (k*n) n)
  at_one : ∀k:ℕ,2≤k→∀δ:ℝ,0<δ→∃e:ℝ,0<e ∧ e<1/2 ∧
    ∀(p:Bias)(n:ℕ),2≤n→1-e≤(siteLaw p).real (relaxedHorizontal 0 0 n n) →
      1-δ≤(siteLaw p).real (relaxedHorizontal 0 0 (k*n) n)

theorem one_scale_of_finite_rsw (H:FiniteBernoulliRSW):
    ∃e:ℝ,0<e ∧ e<1/2 ∧ ∀ε:ℝ,ε≤e→OneScaleRSW ε:=by
  let δ:ℝ:=Real.exp (-1)/14400
  obtain ⟨e,ep,eh,T⟩:=H.at_one 20 (by decide) δ (by dsimp [δ];positivity)
  refine ⟨e,ep,eh,?_⟩
  intro ε le p _ n np small
  rw [←core_eq np] at small
  have inv:=square_reverse p np
  have high:1-e≤(siteLaw (unitInterval.symm p)).real (relaxedHorizontal 0 0 n n):=by
    rw [←core_eq np];linarith only [le,small,inv]
  have wide:=T (unitInterval.symm p) n np high
  have big:3≤20*n:=by omega
  rw [←core_eq (show 2≤20*n by omega)] at wide
  rw [←core_eq np]
  have upper:=crossing_reverse p np big
  dsimp only [δ] at wide
  linarith only [upper,wide]

theorem finite_rsw_supplies_both (R:FiniteBernoulliRSW)
    (product:∀e:ℝ,0<e→e<1/2→∃g η:ℝ,0<g ∧ 0<η ∧ LowerLengthProduct e g η):
    (∀e:ℝ,0<e→e<1/2→∃q g η:ℝ,PublishedStrips e q g η) ∧
    (∃e:ℝ,0<e ∧ e<1/2 ∧ ∀ε:ℝ,ε≤e→PublishedMinorityRectangle ε (Real.exp 1) (1/2)):=by
  constructor
  · intro e ep eh
    obtain ⟨g,η,gp,ηp,P⟩:=product e ep eh
    have low:PositiveAspectRSW:=fun d dp dh=>R.positive 1606 (by decide) d dp (by linarith)
    obtain ⟨q,Q⟩:=strips_from_finite_rsw ep eh gp ηp low P
    exact ⟨q,g,η,Q⟩
  · obtain ⟨e,ep,eh,W⟩:=one_scale_of_finite_rsw R
    exact ⟨e,ep,eh,fun ε he=>tail_of_one_scale (by linarith) (W ε he)⟩

#print axioms one_scale_of_finite_rsw
#print axioms finite_rsw_supplies_both
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end
