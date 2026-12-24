import ExactCyclotomicReduction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
namespace KiwiLean.P3a
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-- A normalized integer polynomial with only torsion roots divides a fixed
power of one binomial. The exponent works for every root simultaneously. -/
theorem torsion_polynomial_dvd_binomial_pow (R : ℤ[X]) (hR : R.coeff 0 = 1)
    (ht : ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y ^ n = 1) :
    ∃ L : ℕ, 0 < L ∧ R ∣ (X ^ L - 1)^R.natDegree := by
  classical
  let f := algebraMap ℤ ℂ
  let P := R.map f
  have hP0 : P ≠ 0 := by
    intro he
    have H := congrArg (fun q : ℂ[X] => q.coeff 0) he
    change (R.map f).coeff 0 = (0 : ℂ[X]).coeff 0 at H
    rw [coeff_map,hR,map_one,coeff_zero] at H
    exact one_ne_zero H
  let S := P.roots.toFinset
  have hroot (y : ℂ) (hy : y ∈ S) : ∃ n : ℕ, 0 < n ∧ y^n = 1 :=
    ht y ((P.mem_roots hP0).mp (Multiset.mem_toFinset.mp hy))
  choose n hn using hroot
  let ord (y : S) : ℕ := n y y.2
  let L : ℕ := ∏ y : S, ord y
  have Lpos : 0 < L := Finset.prod_pos (fun y _ => (hn y y.2).1)
  have htors (y : ℂ) (hy : P.IsRoot y) : y^L = 1 := by
    have hmem : y ∈ S := Multiset.mem_toFinset.mpr ((P.mem_roots hP0).mpr hy)
    let yy : S := ⟨y,hmem⟩
    have hd : ord yy ∣ L := Finset.dvd_prod_of_mem ord (Finset.mem_univ yy)
    obtain ⟨q,hq⟩ := hd
    rw [hq,pow_mul,(hn y hmem).2,one_pow]
  let V : ℤ[X] := X^L - 1
  have hv : V.Monic := monic_X_pow_sub_C 1 Lpos.ne'
  have hvmap : (V.map f).Monic := hv.map f
  have H (y : ℂ) : P.rootMultiplicity y ≤ ((V.map f)^R.natDegree).rootMultiplicity y := by
    by_cases hz : P.IsRoot y
    · have hY : (V.map f).IsRoot y := by
        change ((X ^ L - 1 : ℤ[X]).map f).eval y = 0
        simp [htors y hz]
      have hpos := (rootMultiplicity_pos (p:=V.map f) (x:=y) hvmap.ne_zero).mpr hY
      have hdegree : P.natDegree = R.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
      rw [rootMultiplicity_pow_nonzero _ hvmap.ne_zero]
      exact (((count_roots (a:=y) P) ▸ (Multiset.count_le_card y P.roots)).trans (P.card_roots'.trans_eq hdegree)).trans
         (Nat.le_mul_of_pos_right _ hpos)
    · rw [rootMultiplicity_eq_zero hz]; exact Nat.zero_le _
  have hdiv : R.map f ∣ (V^R.natDegree).map f := by
    rw [Polynomial.map_pow]
    apply (IsAlgClosed.splits P).dvd_of_roots_le_roots hP0
    rw [Multiset.le_iff_count]
    intro y
    rw [count_roots,count_roots]
    exact H y
  exact ⟨L, Lpos, dvd_over_integers_of_normalized_complex_dvd hR hdiv⟩

/-- The torsion numerator is a product of cyclotomic polynomials, up to
a unit. Their positive indices can all be taken to divide one integer. -/
theorem torsion_polynomial_cyclotomic_factors (R : ℤ[X]) (hR : R.coeff 0 = 1)
    (ht : ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y ^ n = 1) :
    ∃ (L : ℕ) (D : Multiset ℕ), 0 < L ∧ (∀ d ∈ D, d ∈ L.divisors) ∧
      Associated (D.map (fun d => cyclotomic d ℤ)).prod R := by
  classical
  obtain ⟨L,hL,hD⟩ := torsion_polynomial_dvd_binomial_pow R hR ht
  have hn : R ≠ 0 := by intro h; rw [h, coeff_zero] at hR; omega
  have hfac (p : ℤ[X]) (hp : p ∈ normalizedFactors R) :
      ∃ d ∈ L.divisors, Associated (cyclotomic d ℤ) p := by
    have H := prime_of_normalized_factor p hp
    have hpdiv : p ∣ (X^L - 1 : ℤ[X]) :=
      H.dvd_of_dvd_pow ((dvd_of_mem_normalizedFactors hp).trans hD)
    rw [← prod_cyclotomic_eq_X_pow_sub_one hL ℤ] at hpdiv
    obtain ⟨d,hd,hpd⟩ := (Prime.dvd_finsetProd_iff H _).mp hpdiv
    exact ⟨d,hd, (H.irreducible.associated_of_dvd
      (cyclotomic.irreducible (Nat.pos_of_mem_divisors hd)) hpd).symm⟩
  have hgroup : ∀ s : Multiset ℤ[X],
      (∀ p ∈ s, ∃ d ∈ L.divisors, Associated (cyclotomic d ℤ) p) →
        ∃ D : Multiset ℕ, (∀ d ∈ D, d ∈ L.divisors) ∧
          Associated (D.map (fun d => cyclotomic d ℤ)).prod s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro; exact ⟨0, by simp, by simp⟩
    | cons p s ih =>
      intro h
      obtain ⟨d,hd,hp⟩ := h p (Multiset.mem_cons_self _ _)
      obtain ⟨D,hDs,hAs⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
      refine ⟨d ::ₘ D, ?_, ?_⟩
      · intro t h
        rcases Multiset.mem_cons.mp h with rfl | hh
        · exact hd
        · exact hDs _ hh
      · simpa only [Multiset.map_cons,Multiset.prod_cons] using hp.mul_mul hAs
  obtain ⟨D,hd,hA⟩ := hgroup (normalizedFactors R) hfac
  exact ⟨L,D,hL,hd,hA.trans (prod_normalizedFactors hn)⟩

/-- There is no factor at one, and normalization fixes the unit. -/
theorem torsion_polynomial_eq_cyclotomic_product (R : ℤ[X]) (hR : R.coeff 0 = 1)
    (hR1 : R.eval 1 ≠ 0)
    (ht : ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y ^ n = 1) :
    ∃ D : Multiset ℕ, (∀ d ∈ D, 1 < d) ∧ R = (D.map (fun d => cyclotomic d ℤ)).prod := by
  obtain ⟨L,D,_,hdiv,hA⟩ := torsion_polynomial_cyclotomic_factors R hR ht
  obtain ⟨u,hu⟩ := hA
  have hn1 : (1 : ℕ) ∉ D := by
    intro ht
    have H := congrArg (fun p : ℤ[X] => p.eval 1) hu
    rw [eval_mul, eval_multiset_prod, Multiset.map_map] at H
    have hzero : (0 : ℤ) ∈ D.map ((fun p : ℤ[X] => p.eval 1) ∘ fun n => cyclotomic n ℤ) := by
      exact Multiset.mem_map.mpr ⟨1,ht,by simp [cyclotomic_one]⟩
    rw [Multiset.prod_eq_zero hzero, zero_mul] at H
    exact hR1 H.symm
  have hd (d : ℕ) (h : d ∈ D) : 1 < d :=
    Nat.lt_of_le_of_ne (Nat.pos_of_mem_divisors (hdiv d h)) (fun he => hn1 (he ▸ h))
  have hv : ((D.map (fun n => cyclotomic n ℤ)).prod).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_multiset_prod,Multiset.map_map]
    apply Multiset.prod_eq_one
    intro d hdmem
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hdmem
    exact (coeff_zero_eq_eval_zero _).symm.trans (cyclotomic_coeff_zero ℤ (hd j hj))
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have H := congrArg (fun p : ℤ[X] => p.coeff 0) hu
  rw [mul_coeff_zero,hv,one_mul,hR,← hc,coeff_C_zero] at H
  rw [← hc,H,map_one,mul_one] at hu
  exact ⟨D,hd,hu.symm⟩

#print axioms torsion_polynomial_eq_cyclotomic_product
#print axioms torsion_polynomial_cyclotomic_factors
#print axioms torsion_polynomial_dvd_binomial_pow
end KiwiLean.P3a
