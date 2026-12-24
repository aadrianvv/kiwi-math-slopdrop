module

public import KiwiLean.P16a.QuantileSupplyHarmonic

/-! A one-sided normal order estimate. Retaining the additive error in
the first moment allows us to use primes all the way up to n. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
noncomputable section

namespace Quantile
open KiwiLean.P16a.Dense

private def count (x : ℕ) : ℝ := x.primeFactors.card

private lemma regroup (n : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ Icc 1 n, count x * g x =
      ∑ p ∈ Nat.primesLE n, ∑ x ∈ multiples n p, g x := by
  simp only [multiples,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hh : (Nat.primesLE n).filter (fun p => p ∣ x) = x.primeFactors := by
    refine Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
        (mem_filter.mp hp).2,Nat.ne_of_gt (mem_Icc.mp hx).1⟩
    · exact mem_filter.mpr ⟨primeFactors_subset Subset.rfl hx hp,(Nat.mem_primeFactors.mp hp).2.1⟩
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,count]

private lemma count_first (n : ℕ) :
    (n:ℝ) * Dense.harmonic n ≤ ∑ x ∈ Icc 1 n, count x + n := by
  have he := regroup n (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  rw [he,Dense.harmonic,mul_sum]
  have hsub : Nat.primesLE n ⊆ Icc 1 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_of_mem_primesLE hp⟩
  have hc : (Nat.primesLE n).card ≤ n := by simpa using card_le_card hsub
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, (((multiples n p).card:ℝ) + 1) := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.prime_of_mem_primesLE hp).pos
      rw [← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr h), multiples_card n h,add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := n) h).le
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (Nat.cast_le.mpr hc)

private lemma intersection (n : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ((multiples n p ∩ multiples n q).card:ℝ) ≤
      (n:ℝ) * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ + if p = q then (n:ℝ) * (p:ℝ)⁻¹ else 0 := by
  by_cases he : p = q
  · subst q
    rw [inter_self, multiples_card n hp.pos, ite_eq_left rfl]
    refine le_trans (Nat.cast_div_le (α := ℝ)) ?_
    rw [div_eq_mul_inv]
    exact le_add_of_nonneg_left (by positivity)
  have hs : multiples n p ∩ multiples n q ⊆ multiples n (p*q) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
      ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd
        (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
  rw [multiples_card n (Nat.mul_pos hp.pos hq.pos),ite_eq_right he,add_zero]
  refine le_trans (Nat.cast_div_le (α := ℝ)) ?_
  rw [Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_assoc]

private lemma count_second (n : ℕ) :
    ∑ x ∈ Icc 1 n, (count x)^2 ≤
      (n:ℝ) * Dense.harmonic n * Dense.harmonic n + n * Dense.harmonic n := by
  simp_rw [sq]
  rw [regroup]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, ((n:ℝ) * (p:ℝ)⁻¹ * Dense.harmonic n + (n:ℝ) * (p:ℝ)⁻¹) := by
      refine sum_le_sum fun p hp => ?_
      have he := regroup n (fun x => if x ∈ multiples n p then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero, ← sum_filter,filter_mem_eq_inter,sum_const,
        nsmul_eq_mul] at he
      rw [show Icc 1 n ∩ multiples n p = multiples n p from inter_eq_right.mpr (filter_subset _ _)] at he
      rw [he]
      refine (sum_le_sum (fun q hq => intersection n (Nat.prime_of_mem_primesLE hq)
        (Nat.prime_of_mem_primesLE hp))).trans_eq ?_
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',ite_eq_left hp]
      unfold Dense.harmonic
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum]; rfl

private lemma variance (n : ℕ) :
    ∑ x ∈ Icc 1 n, (count x - Dense.harmonic n)^2 ≤ 3 * n * Dense.harmonic n := by
  simp only [sub_sq, mul_right_comm (2:ℝ) (count _),sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h : 0 ≤ Dense.harmonic n := sum_nonneg fun _ _ => by positivity
  linarith only [count_second n, mul_le_mul_of_nonneg_right (count_first n) h]

private lemma count_low {n : ℕ} {η ε : ℝ} (hn : 1 < (n:ℝ))
    (hη : 0 < η) (he : 0 < ε) (he' : ε < 1)
    (h₁ : 2 / ε ≤ Dense.harmonic n) (h₂ : 12 / (η * ε^2) ≤ Dense.harmonic n) :
    (#{x ∈ Icc 1 n | ¬ (1-ε)*log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) ≤ η * n := by
  let H := Dense.harmonic n
  let A := (Icc 1 n).filter (fun x => ¬ (1-ε)*log (log n) ≤ (x.primeFactors.card:ℝ))
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h₁
  have hh (x : ℕ) (hx : x ∈ A) : (ε * H / 2)^2 ≤ (count x - H)^2 := by
    have hu : count x < (1-ε)*log (log n) := lt_of_not_ge (mem_filter.mp hx).2
    rw [← neg_sq (count x - H)]
    apply pow_le_pow_left₀ (by positivity)
    unfold H
    linarith only [hu, he, (div_le_iff₀ he).mp h₁,
      mul_le_mul_of_nonneg_left (harmonic_sharp hn) (sub_nonneg.mpr he'.le)]
  have ha := A.card_nsmul_le_sum _ _ hh
  rw [nsmul_eq_mul] at ha
  have hv := ha.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun x _ _ => sq_nonneg (count x - H))).trans (variance n))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (ε * H / 2)^2)
  refine hv.trans ?_
  have h₃ : 12 ≤ H * (η * ε^2) := (div_le_iff₀ (by positivity)).mp h₂
  change 3 * n * H ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (n:ℝ)*H)]

end Quantile

/-- All but an arbitrary fraction of the interval have at least
`(1-ε) log log n` distinct prime factors. -/
theorem quantile_typical {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (1-η)*n ≤
      (#{x ∈ Icc 1 n | (1-ε)*log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) := by
  have hj := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, hj.eventually_ge_atTop (2/ε + 1),
    hj.eventually_ge_atTop (12 / (η * ε^2) + 1)] with n hn h₁ h₂
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hh := Quantile.harmonic_sharp hn'
  change 2 / ε + 1 ≤ log (log n) at h₁
  change 12 / (η * ε^2) + 1 ≤ log (log n) at h₂
  have hb := Quantile.count_low hn' hη he he' (by linarith) (by linarith)
  have hc := card_filter_add_card_filter_not (s := Icc 1 n) (fun x =>
    (1-ε)*log (log n) ≤ (x.primeFactors.card:ℝ))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hr := congrArg (Nat.cast (R := ℝ)) hc
  rw [Nat.cast_add] at hr
  linarith only [hb,hr]

end
end KiwiLean.P16a
