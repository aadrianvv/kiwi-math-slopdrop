module

public import KiwiLean.P1aSupport.P1aGreedy
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

theorem next_bound_linear {ι : Type*} {stock cuts : ι → ℕ} {t : ℝ}
    (hs : CutState stock cuts t) (i : ι) :
    t*((cuts i:ℝ)-1) ≤ (stock i:ℝ)-(cuts i:ℝ)+1 := by
  by_cases h : 1 < cuts i
  · have H := hs.above i h
    unfold excess at H
    rw [Nat.cast_sub (by omega : 1 ≤ cuts i)] at H
    simp only [Nat.cast_one] at H
    have Hpos : 0 < (cuts i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h)
    have H' := (le_div_iff₀ Hpos).mp ((le_sub_iff_add_le).mp H)
    nlinarith
  · have HE : cuts i = 1 := by have := hs.positive i; omega
    rw [HE]
    simp

theorem rate_identity {p c x : ℕ} (hx : 0 < x) :
    (p:ℝ)*excess c x = (c:ℝ)-(x:ℝ) + ((p:ℝ)-(x:ℝ))*excess c x := by
  have H : (x:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold excess
  field_simp [H]
  ring

/-- At the stopping sum, every set of fewer than r colors satisfies
the required slack bound. No ordering of the top r−1 colors is needed. -/
theorem slack_at_stopping_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (hp : 1 < p) (stock cuts : ι → ℕ) {t : ℝ}
    (hc : ∀ i, stock i < p) (hs : CutState stock cuts t)
    (ht : 1/((p:ℝ)-1) ≤ t) (hSum : ∑ i, cuts i = r*(p-1)+Fintype.card ι)
    (I : Finset ι) (hI : I.card < r) :
    (p:ℝ)*(∑ i ∈ I, excess (stock i) (cuts i)) ≤
      (∑ i, (stock i:ℝ)) - (p:ℝ)*(r:ℝ) := by
  classical
  let J := Finset.univ \ I
  let B : ℝ := ∑ i ∈ I, ((p:ℝ)-(cuts i:ℝ))
  let e (i : ι) : ℝ := (stock i:ℝ)-(cuts i:ℝ)
  have hP : (0:ℝ)<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  have hR : (0:ℝ) ≤ (r:ℝ)-(I.card:ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hI.le)
  have hT : 1 ≤ t*((p:ℝ)-1) := (div_le_iff₀ hP).mp ht
  have hsplit (f : ι → ℝ) : ∑ i ∈ I, f i + ∑ i ∈ J, f i = ∑ i, f i := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ I)
  have hCard : (J.card:ℝ)+(I.card:ℝ) = Fintype.card ι := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [J] using (show (J.card:ℝ)+(I.card:ℝ) = (Finset.univ : Finset ι).card by exact_mod_cast h)
  have hS : (∑ i, (cuts i:ℝ)) = (r:ℝ)*((p:ℝ)-1)+Fintype.card ι := by
    have H := congrArg (fun x : ℕ => (x:ℝ)) hSum
    simpa [Nat.cast_sum,Nat.cast_sub hp.le] using H
  have hBI : (∑ i ∈ I, ((cuts i:ℝ)-1)) =
      ((p:ℝ)-1)*(I.card:ℝ) - B := by
    unfold B
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  have hBJ : (∑ i ∈ J, ((cuts i:ℝ)-1)) =
      ((r:ℝ)-(I.card:ℝ))*((p:ℝ)-1)+B := by
    have H := hsplit (fun i => (cuts i:ℝ)-1)
    rw [hBI] at H
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hS] at H
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring_nf at H ⊢
    linarith
  have HJ : t*B ≤ (∑ i ∈ J, e i)+(Fintype.card ι:ℝ)-r := by
    have W := Finset.sum_le_sum (s := J) (fun i _ => next_bound_linear hs i)
    change (∑ i ∈ J, t*((cuts i:ℝ)-1)) ≤ ∑ i ∈ J, (e i+1) at W
    rw [← Finset.mul_sum,hBJ,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at W
    have Q := mul_le_mul_of_nonneg_left hT hR
    nlinarith
  have HI : (p:ℝ)*(∑ i ∈ I, excess (stock i) (cuts i)) ≤
      (∑ i ∈ I, e i)+t*B := by
    rw [Finset.mul_sum]
    change _ ≤ (∑ i ∈ I, e i)+t*(∑ i ∈ I,((p:ℝ)-(cuts i:ℝ)))
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [rate_identity (hs.positive i)]
    have HR : (0:ℝ) ≤ (p:ℝ)-(cuts i:ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (hs.bounded i).trans (hc i).le)
    have HH := mul_le_mul_of_nonneg_left (hs.below i) HR
    unfold e
    linarith
  have HE := hsplit e
  have Htotal : ∑ i, e i = (∑ i,(stock i:ℝ))-(∑ i,(cuts i:ℝ)) := by
    simp only [e,Finset.sum_sub_distrib]
  rw [Htotal,hS] at HE
  linarith

#print axioms slack_at_stopping_sum
end KiwiLean.P1a
