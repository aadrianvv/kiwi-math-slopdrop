import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! # One witness per source scale for a family of lower angular bounds

The witness is chosen before the comparison mesh or its coefficient is
known.  It nearly minimizes a quotient with a *buffered* angular
denominator.  No minimum or compactness of the family of domains is
assumed. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter

/-- At fixed source scale there is a single marked object testing all
coefficients above `l`. A quarter-tolerance buffer will later absorb
mesh comparison error. -/
theorem one_witness {X : Type*} (W : X → Prop) (m f : X → ℝ)
    {τ l : ℝ} (tp : 0 < τ) (lp : 0 < l)
    (exists_large : ∃ q, W q ∧ 2*τ < m q)
    (nn : ∀ q, W q → 0 ≤ f q) (cap : ∀ q, W q → m q ≤ 1) :
    ∃ q, W q ∧ 3*τ/2 < m q ∧
      ∀ K : ℝ, l ≤ K → K*(m q-3*τ/2) ≤ f q →
        ∀ x, W x → K*(m x-2*τ) ≤ f x := by
  let S : Set ℝ := {v | ∃ x, W x ∧ 3*τ/2 < m x ∧ v = f x/(m x-3*τ/2)}
  have ne : S.Nonempty := by
    obtain ⟨q,hq,hl⟩ := exists_large
    exact ⟨_,q,hq,by linarith,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0,?_⟩
    rintro z ⟨q,hw,hg,rfl⟩
    exact div_nonneg (nn q hw) (sub_nonneg.mpr hg.le)
  let e := l*τ/2
  have ep : 0 < e := by dsimp [e]; positivity
  obtain ⟨v,⟨q,wq,gq,hv⟩,near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) ep)
  refine ⟨q,wq,gq,?_⟩
  intro K kl test x wx
  have kp := lp.trans_le kl
  by_cases gx : m x ≤ 2*τ
  · exact (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr gx)).trans (nn x wx)
  have lower : 3*τ/2 < m x := by linarith
  have qtest : K ≤ v := by rw [hv,le_div_iff₀ (sub_pos.mpr gq)]; exact test
  have ins : f x/(m x-3*τ/2) ∈ S := ⟨x,wx,lower,rfl⟩
  have price := csInf_le bd ins
  have raw : (K-e)*(m x-3*τ/2) ≤ f x :=
    (le_div_iff₀ (sub_pos.mpr lower)).mp (by linarith)
  have budget := mul_le_mul_of_nonneg_left (show m x-3*τ/2 ≤ 1 by linarith [cap x wx]) ep.le
  have pay := mul_le_mul_of_nonneg_right kl tp.le
  dsimp only [e] at raw budget
  nlinarith only [raw,budget,pay]

/-- Passing between actual (unconditioned) event masses never uses
independence. The lower bound is only needed for the target denominator. -/
theorem price_one_sided {sn sm bn bm xn xm B c h : ℝ}
    (cp : 0 < c) (hp : 0 ≤ h) (snpos : 0 < sn) (cms : c ≤ sm)
    (bn0 : 0 ≤ bn) (bm0 : 0 ≤ bm) (bn1 : bn ≤ sn) (bm1 : bm ≤ sm)
    (xn0 : 0 ≤ xn) (xnB : xn ≤ B)
    (ring : sn ≤ sm+h) (hit : bm ≤ bn+h) (scale : xm ≤ xn+h) :
    (bm/sm)*xm ≤ (bn/sn)*xn + h*(2*B/c+1) := by
  have smp := cp.trans_le cms
  have q0 := div_nonneg bn0 snpos.le
  have q1 : bn/sn ≤ 1 := (div_le_one snpos).mpr bn1
  have u0 := div_nonneg bm0 smp.le
  have u1 : bm/sm ≤ 1 := (div_le_one smp).mpr bm1
  have qeq := div_mul_cancel₀ bn snpos.ne'
  have middle := mul_le_mul_of_nonneg_left ring q0
  have budget := mul_le_mul_of_nonneg_right q1 hp
  have price : bm/sm ≤ bn/sn+2*h/c := by
    rw [div_le_iff₀ smp]
    have room := mul_le_mul_of_nonneg_left cms (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hp) cp.le)
    have ceq := div_mul_cancel₀ (2*h) cp.ne'
    nlinarith only [hit,middle,qeq,budget,room,ceq]
  have first := mul_le_mul_of_nonneg_left scale u0
  have second := mul_le_mul_of_nonneg_right price xn0
  have third := mul_le_mul_of_nonneg_right u1 hp
  have fourth := mul_le_mul_of_nonneg_left xnB (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hp) cp.le)
  have eq : h*(2*B/c+1) = (2*h/c)*B + h := by ring
  rw [eq]
  nlinarith only [first,second,third,fourth]

/-- The probability of the conditioning ring need not converge, or
even compare between meshes. It suffices that the two nonzero
outcomes of the three-valued signed mark compare in opposite
directions. -/
theorem signed_price {sn sm bn bm xn xm B c h : ℝ}
    (cp : 0 < c) (hp : 0 ≤ h) (snpos : 0 < sn) (cms : c ≤ sm)
    (bn0 : 0 ≤ bn) (bm0 : 0 ≤ bm) (bn1 : bn ≤ sn) (bm1 : bm ≤ sm)
    (xn0 : 0 ≤ xn) (xnB : xn ≤ B)
    (hit : bm ≤ bn+h) (miss : sn-bn ≤ sm-bm+h) (scale : xm ≤ xn+h) :
    (bm/sm)*xm ≤ (bn/sn)*xn + h*(B/c+1) := by
  have smp := cp.trans_le cms
  have q0 := div_nonneg bn0 snpos.le
  have q1 : bn/sn ≤ 1 := (div_le_one snpos).mpr bn1
  have u0 := div_nonneg bm0 smp.le
  have u1 : bm/sm ≤ 1 := (div_le_one smp).mpr bm1
  have qeq := div_mul_cancel₀ bn snpos.ne'
  have pay1 := mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr q1)
  have pay2 := mul_le_mul_of_nonneg_left miss q0
  have price : bm/sm ≤ bn/sn+h/c := by
    rw [div_le_iff₀ smp]
    have room := mul_le_mul_of_nonneg_left cms (div_nonneg hp cp.le)
    have ceq := div_mul_cancel₀ h cp.ne'
    nlinarith only [pay1,pay2,qeq,room,ceq]
  have first := mul_le_mul_of_nonneg_left scale u0
  have second := mul_le_mul_of_nonneg_right price xn0
  have third := mul_le_mul_of_nonneg_right u1 hp
  have fourth := mul_le_mul_of_nonneg_left xnB (div_nonneg hp cp.le)
  have eq : h*(B/c+1) = (h/c)*B + h := by ring
  rw [eq]
  nlinarith only [first,second,third,fourth]

#print axioms signed_price
#print axioms one_witness
#print axioms price_one_sided
end KiwiLean.R404.RingTransfer
