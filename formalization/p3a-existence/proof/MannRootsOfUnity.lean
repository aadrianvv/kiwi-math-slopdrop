import MannPrimeStep
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def mannExponent (s : ℕ) : ℕ :=
  ∏ p∈(Finset.range (s+1)).filter Nat.Prime,p

/-- Rational minimal vanishing sums of roots of unity, normalized to
contain one, have squarefree orders with no prime above their length. -/
theorem mann_normalized_root_orders {ι : Type*} (T : Finset ι) (c : ι→ℚ)
    (u : ι→ℂ) (i₀ : ι) (hi₀ : i₀∈T) (hu₀ : u i₀=1)
    (hT : ∑ i∈T,(c i:ℂ)*u i=0)
    (hmin : ∀ V ⊂ T, V.Nonempty → (∑ i∈V,(c i:ℂ)*u i)≠0)
    (hcommon : ∃ n : ℕ, 0<n ∧ ∀ i∈T,u i^n=1) :
    ∀ i∈T,u i^mannExponent T.card=1 := by
  classical
  let R (m : ℕ) := 0<m ∧ ∃ z : ℂ, IsPrimitiveRoot z m ∧ ∃ e : ι→ℕ, ∀ i∈T,u i=z^e i
  have H : ∃ m,R m := by
    obtain ⟨n,hn,hN⟩ := hcommon
    let : NeZero n := ⟨hn.ne'⟩
    let z := Complex.exp (2*Real.pi*Complex.I/(n:ℂ))
    have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hrepr (i : ι) : ∃ a : ℕ, i∈T → u i=z^a := by
      by_cases hi : i∈T
      · obtain ⟨a,_,ha⟩ := hz.eq_pow_of_pow_eq_one (hN i hi)
        exact ⟨a,fun _ => ha.symm⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose e he using hrepr
    exact ⟨n,hn,z,hz,e,he⟩
  let m := Nat.find H
  obtain ⟨hm,z,hz,e,he⟩ := Nat.find_spec H
  have hPrime (p : ℕ) (hp : p.Prime) (hdvd : p∣m) :
      p≤T.card ∧ ¬p*p∣m := by
    let d := m/p
    have hmd : m=p*d := by
      change m=p*(m/p)
      rw [mul_comm,Nat.div_mul_cancel hdvd]
    have hd : 0<d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
    have hdz : d<m := by
      rw [hmd]
      nth_rw 1 [←one_mul d]
      exact Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    by_contra ht
    have hbad : p∣d ∨ T.card<p := by
      by_cases h : p≤T.card
      · left
        have hpp : p*p∣m := by
          by_contra h'
          exact ht ⟨h,h'⟩
        obtain ⟨q,hq⟩ := hpp
        refine ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        calc
          p*d = m := hmd.symm
          _ = p*p*q := hq
          _ = p*(p*q) := mul_assoc _ _ _
      · right
        omega
    have hZ : IsPrimitiveRoot z (p*d) := hmd ▸ hz
    have hsum : ∑ i∈T,(c i:ℂ)*z^e i=0 := by
      refine (Finset.sum_congr rfl fun i hi => ?_).trans hT
      rw [←he i hi]
    have hblock (V : Finset ι) (hV : V ⊂ T) (hVn : V.Nonempty) :
        (∑ i∈V,(c i:ℂ)*z^e i)≠0 := by
      have hh : ∑ i∈V,(c i:ℂ)*z^e i = ∑ i∈V,(c i:ℂ)*u i :=
        Finset.sum_congr rfl (fun i hi => by rw [←he i (hV.le hi)])
      rw [hh]
      exact hmin V hV hVn
    have Hr := mann_prime_residue_step T c e z p d hp hd hZ hsum hblock hbad
    have H0 : p∣e i₀ := hdvd.trans ((hz.pow_eq_one_iff_dvd (e i₀)).mp ((he i₀ hi₀).symm.trans hu₀))
    have Hi (i : ι) (hi : i∈T) : p∣e i :=
      Nat.dvd_of_mod_eq_zero ((Hr i hi i₀ hi₀).trans (Nat.mod_eq_zero_of_dvd H0))
    have hw : IsPrimitiveRoot (z^p) d := by
      have hg : (p*d).gcd p=p := Nat.gcd_eq_right (dvd_mul_right p d)
      have H' := hZ.pow_div_gcd p (by rw [hg]; exact hp.ne_zero)
      rwa [hg,Nat.mul_div_cancel_left d hp.pos] at H'
    have hrep : R d := ⟨hd,z^p,hw,fun i => e i/p,fun i hi => by
      rw [he i hi,←pow_mul,Nat.mul_comm p,Nat.div_mul_cancel (Hi i hi)]⟩
    exact (not_le_of_gt hdz) (Nat.find_min' H hrep)
  have hsf : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr
    (fun p hp h => (hPrime p hp (dvd_of_mul_right_dvd h)).2 h)
  have hdiv : m∣mannExponent T.card := by
    have hs : m.primeFactors ⊆ (Finset.range (T.card+1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hprime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPrime p hprime hpd).1),hprime⟩
    rw [mannExponent,←Nat.prod_primeFactors_of_squarefree hsf]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  intro i hi
  rw [he i hi,←pow_mul]
  exact (hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right hdiv _)

theorem mannExponent_dvd {a b : ℕ} (h : a≤b) : mannExponent a∣mannExponent b := by
  classical
  unfold mannExponent
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_succ h)),hh⟩

/-- A rational sum of powers of a root of unity supplies a collision
between two distinct terms after the bounded Mann exponent. -/
theorem mann_relation_has_bounded_collision {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (c : ι→ℚ) (hc : ∀ i∈T,c i≠0) (e : ι→ℕ)
    (z : ℂ) (m : ℕ) (hm : 0<m) (hz : z^m=1)
    (h : ∑ i∈T,(c i:ℂ)*z^e i=0) :
    ∃ i∈T,∃ j∈T,i≠j ∧ (z^e i)^mannExponent T.card=(z^e j)^mannExponent T.card := by
  classical
  have hz0 : z≠0 := by
    intro he
    rw [he,zero_pow hm.ne'] at hz
    exact zero_ne_one hz
  obtain ⟨S,hST,hS2,hS,hmin⟩ := exists_minimal_vanishing_block T hT
    (fun i => (c i:ℂ)*z^e i) (fun i hi => mul_ne_zero (by exact_mod_cast hc i hi) (pow_ne_zero _ hz0)) h
  obtain ⟨j,hj,i,hi,hji⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
  let u (j : ι) := z^e j/z^e i
  have hiu : u i=1 := div_self (pow_ne_zero _ hz0)
  have he (V : Finset ι) : (∑ j∈V,(c j:ℂ)*u j) = (∑ j∈V,(c j:ℂ)*z^e j)/z^e i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  have hsum : ∑ j∈S,(c j:ℂ)*u j=0 := by rw [he,hS,zero_div]
  have hU (V : Finset ι) (hV : V ⊂ S) (hVn : V.Nonempty) :
      (∑ i∈V,(c i:ℂ)*u i)≠0 := by
    rw [he]
    exact div_ne_zero (hmin V hV hVn) (pow_ne_zero _ hz0)
  have hpower (j : ι) : u j^m=1 := by
    change (z^e j/z^e i)^m=1
    rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm (e j) m,Nat.mul_comm (e i) m,pow_mul,pow_mul,
      hz,one_pow,one_pow,div_self one_ne_zero]
  have H := mann_normalized_root_orders S c u i hi hiu hsum hU ⟨m,hm,fun j _ => hpower j⟩ j hj
  obtain ⟨q,hq⟩ := mannExponent_dvd (Finset.card_le_card hST)
  have H' : u j ^ mannExponent T.card=1 := by rw [hq,pow_mul,H,one_pow]
  change (z^e j/z^e i)^mannExponent T.card=1 at H'
  rw [div_pow] at H'
  have HH := (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hz0))).mp H'
  exact ⟨j,hST hj,i,hST hi,hji,by simpa only [one_mul] using HH⟩

#print axioms mann_relation_has_bounded_collision
#print axioms mann_normalized_root_orders
end KiwiLean.P3a
