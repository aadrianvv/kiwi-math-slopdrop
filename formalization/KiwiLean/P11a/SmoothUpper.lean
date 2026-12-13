import KiwiLean.P11a.DivisorWitness
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

/-! Upper-bound prefix argument for prime factors at most the lower cutoff. -/

namespace KiwiLean.P11a
open Finset

/-- If an integer has exactly eleven divisors in the interval, its part
supported on primes at most (y) has size at most (y^{12}). -/
theorem le_pow_of_smoothDvd_eleven {n a y z : ℕ} (hn : n ≠ 0)
    (hy : 2 ≤ y) (hz : y^13 ≤ z) (ha : a ∣ n)
    (hsm : ∀ p ∈ a.primeFactorsList, p ≤ y)
    (hcount : (intervalDivisors n y z).card = 11) :
    a ≤ y^12 := by
  by_contra! hlarge
  have ha0 : a ≠ 0 := by omega
  let l := a.primeFactorsList
  let F : ℕ → ℕ := fun i => (l.take i).prod
  have hp (i : ℕ) (hi : i < l.length) : 1 < l[i] ∧ l[i] ≤ y :=
    ⟨(Nat.prime_of_mem_primeFactorsList (List.getElem_mem hi)).one_lt, hsm _ (List.getElem_mem hi)⟩
  have hstep (i : ℕ) (hi : i < l.length) : F (i+1) = F i * l[i] :=
    List.prod_take_succ l i hi
  have hpos (i : ℕ) : 0 < F i := by
    refine Nat.pos_of_ne_zero ?_
    have hd : F i ∣ a := by
      exact ⟨(l.drop i).prod, (Nat.prod_primeFactorsList ha0).symm.trans
        (List.prod_take_mul_prod_drop l i).symm⟩
    exact fun h => ha0 (zero_dvd_iff.mp (h ▸ hd))
  have hmono : StrictMonoOn F (Set.Iic l.length) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    have hi' : i < l.length := hi
    rw [show Order.succ i = i+1 by rfl, hstep i hi']
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (hp i hi').1 (hpos i)
  have hfull (i : ℕ) (hi : l.length ≤ i) : F i = a := by
    dsimp [F]
    rw [List.take_of_length_le hi]
    exact Nat.prod_primeFactorsList ha0
  have hstart : y < F l.length := by
    rw [hfull _ le_rfl]
    have hy' : y ≤ y^12 := by
      calc
        _ = y^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    exact hy'.trans_lt hlarge
  have h : ∃ i, y < F i := ⟨l.length,hstart⟩
  let k := Nat.find h
  have hk : y < F k := Nat.find_spec h
  have hkl : k ≤ l.length := Nat.find_min' h hstart
  have hk0 : 0 < k := by
    by_contra! hh
    have he : k = 0 := by omega
    rw [he] at hk
    simp [F] at hk
    omega
  have hkbound : F k ≤ y^2 := by
    have hprev : F (k-1) ≤ y := not_lt.mp (Nat.find_min h (show k-1 < k by omega))
    have hi : k-1 < l.length := by omega
    have hm := Nat.mul_le_mul hprev (hp (k-1) hi).2
    rw [← hstep _ hi, show k-1+1 = k by omega] at hm
    simpa [pow_two] using hm
  have hbound (j : ℕ) : F (k+j) ≤ y^(2+j) := by
    induction j with
    | zero => simpa using hkbound
    | succ j ih =>
      by_cases hj : k+j < l.length
      · rw [show k+(j+1) = k+j+1 by omega, hstep _ hj, show 2+(j+1) = 2+j+1 by omega, pow_succ]
        exact Nat.mul_le_mul ih (hp (k+j) hj).2
      · rw [hfull _ (by omega)]
        rw [hfull _ (by omega)] at ih
        exact ih.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hroom : k+11 ≤ l.length := by
    by_contra! hh
    have hb := hbound 10
    rw [hfull _ (by omega)] at hb
    exact (not_le_of_gt hlarge) hb
  let D : Finset ℕ := (range 12).image (fun j => F (k+j))
  have hD : D.card = 12 := by
    dsimp only [D]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hinj := hmono.injOn (show k+i ∈ Set.Iic l.length from by simpa using (by omega : k+i ≤ l.length))
      (show k+j ∈ Set.Iic l.length from by simpa using (by omega : k+j ≤ l.length)) he
    omega
  have hsub : D ⊆ intervalDivisors n y z := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hi' := mem_range.mp hi
    have hdvd : F (k+i) ∣ a := ⟨(l.drop (k+i)).prod,
      (Nat.prod_primeFactorsList ha0).symm.trans (List.prod_take_mul_prod_drop l (k+i)).symm⟩
    have hge := hmono.monotoneOn (show k ∈ Set.Iic l.length from hkl)
      (show k+i ∈ Set.Iic l.length from by simpa using (by omega : k+i ≤ l.length)) (by omega)
    have hu := (hbound i).trans (Nat.pow_le_pow_right (by omega : 0 < y) (by omega : 2+i ≤ 13))
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd.trans ha,hn⟩,hk.trans_le hge,hu.trans hz⟩
  have hc := card_le_card hsub
  omega

/-- Count middle prime factors with multiplicity using the prime powers
that remain inside the interval. This is used after excluding oversize powers. -/
theorem middle_multiplicity_le_eleven {n y z : ℕ} (hn : n ≠ 0)
    (hcount : (intervalDivisors n y z).card = 11)
    (hpowers : ∀ p ∈ n.primeFactors, y < p → p ≤ z → p ^ n.factorization p ≤ z) :
    (∑ p ∈ n.primeFactors.filter (fun p => y < p ∧ p ≤ z), n.factorization p) ≤ 11 := by
  let S := n.primeFactors.filter (fun p => y < p ∧ p ≤ z)
  let T := S.sigma (fun p => range (n.factorization p))
  let f : ((_ : ℕ) × ℕ) → ℕ := fun t => t.1 ^ (t.2+1)
  have hinj : Set.InjOn f (T : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj he
    have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hpi).1).1
    have hq := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hqj).1).1
    obtain ⟨rfl,rfl⟩ := hp.pow_inj hq he
    rfl
  have hsub : T.image f ⊆ intervalDivisors n y z := by
    intro d hd
    obtain ⟨⟨p,i⟩,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,hi⟩ := mem_sigma.mp ht
    obtain ⟨hp',hyp,hpz⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hle : i+1 ≤ n.factorization p := by simpa using mem_range.mp hi
    have hlo : p ≤ p ^ (i+1) := by
      calc
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hprime.pos (by omega)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hprime.pow_dvd_iff_le_factorization hn).mpr hle,hn⟩,
      hyp.trans_le hlo, (Nat.pow_le_pow_right hprime.pos hle).trans (hpowers p hp' hyp hpz)⟩
  have h := card_le_card hsub
  rwa [card_image_of_injOn hinj, card_sigma, hcount, show
    (∑ p ∈ S, #(range (n.factorization p))) = ∑ p ∈ S, n.factorization p by
      simp only [card_range]] at h

/-- At the larger endpoint, at most three prime factors can exceed (z),
counting repeated factors separately. -/
theorem large_multiplicity_le_three {n z : ℕ} (hn : n ≠ 0) (hnz : n ≤ z^4) :
    (n.primeFactorsList.filter (fun p => z < p)).length ≤ 3 := by
  let l := n.primeFactorsList.filter (fun p => z < p)
  have hp : ∀ p ∈ l, z+1 ≤ p := by
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simpa using h
  have hprod : ∀ l' : List ℕ, (∀ p ∈ l', z+1 ≤ p) → (z+1)^l'.length ≤ l'.prod := by
    intro l' h'
    induction l' with
    | nil => simp
    | cons p t ih =>
      rw [List.length_cons, pow_succ, List.prod_cons, mul_comm]
      exact Nat.mul_le_mul (h' _ (by simp)) (ih fun q hq => h' q (by simp [hq]))
  have hdiv : l.prod ∣ n := by
    rw [← Nat.prod_primeFactorsList hn]
    exact (List.filter_sublist ..).prod_dvd_prod
  by_contra! h
  change 3 < l.length at h
  have hp4 : (z+1)^4 ≤ l.prod :=
    (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ l.length)).trans (hprod l hp)
  have hcontra := hp4.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).trans hnz)
  exact (not_le_of_gt (Nat.pow_lt_pow_left (by omega : z < z+1) (by decide : 4 ≠ 0))) hcontra

#print axioms le_pow_of_smoothDvd_eleven
#print axioms middle_multiplicity_le_eleven
#print axioms large_multiplicity_le_three

end KiwiLean.P11a
