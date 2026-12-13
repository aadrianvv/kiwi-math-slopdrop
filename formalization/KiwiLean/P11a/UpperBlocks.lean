import KiwiLean.P11a.DivisorWitness
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.NormNum

/-! A finite obstruction used in the upper-bound argument for Ford's eleven-divisor case. -/

namespace KiwiLean.P11a

open Finset
open scoped BigOperators

private theorem mem_of_prime_dvd_product {S : Finset ℕ}
    (hprime : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (S := S) id).mp h
  rcases (Nat.dvd_prime (hprime q hq)).mp hd with hh | hh
  · exact (hp.ne_one hh).elim
  · simpa only [hh] using hq

/-- Every nonempty subproduct lies in `(y,z]`, and the different subproducts
are distinct. This is the obstruction to four distinct small prime factors. -/
theorem subproducts_card_le_interval {S : Finset ℕ} {n y z : ℕ}
    (hn : n ≠ 0) (hprime : ∀ p ∈ S, p.Prime ∧ y < p)
    (hdiv : (∏ p ∈ S, p) ∣ n) (hz : (∏ p ∈ S, p) ≤ z) :
    2 ^ S.card - 1 ≤ (intervalDivisors n y z).card := by
  let T := S.powerset.erase ∅
  let f : Finset ℕ → ℕ := fun U => ∏ p ∈ U, p
  have sub : ∀ U ∈ T, U ⊆ S := fun _ h => mem_powerset.mp (mem_erase.mp h).2
  have inj : Set.InjOn f (↑T : Set (Finset ℕ)) := by
    intro U hU V hV hEq
    ext p
    have hdir (A B : Finset ℕ) (hA : A ∈ T) (hB : B ∈ T)
        (he : f A = f B) (hp : p ∈ A) : p ∈ B := by
      have hd : p ∣ f A := dvd_prod_of_mem id hp
      rw [he] at hd
      exact mem_of_prime_dvd_product (fun q hq => (hprime q (sub B hB hq)).1)
        (hprime p (sub A hA hp)).1 hd
    exact ⟨hdir U V hU hV hEq, hdir V U hV hU hEq.symm⟩
  have cardT : T.card = 2 ^ S.card - 1 := by
    dsimp [T]
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)), card_powerset]
  rw [← cardT, ← card_image_of_injOn inj]
  apply card_le_card
  intro d hd
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
  have hUS := sub U hU
  have hne : U.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1
  obtain ⟨p,hp⟩ := hne
  have Upos : 0 < f U := Finset.prod_pos fun q hq => (hprime q (hUS hq)).1.pos
  have Spos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hprime q hq).1.pos
  have hsub : f U ∣ ∏ q ∈ S, q := prod_dvd_prod_of_subset U S id hUS
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsub.trans hdiv,hn⟩,
    lt_of_lt_of_le (hprime p (hUS hp)).2 (Nat.le_of_dvd Upos (dvd_prod_of_mem id hp)),
    (Nat.le_of_dvd Spos hsub).trans hz⟩

theorem atMostThreeSmallPrimes {S : Finset ℕ} {n y z : ℕ}
    (hn : n ≠ 0) (hprime : ∀ p ∈ S, p.Prime ∧ y < p)
    (hdiv : (∏ p ∈ S, p) ∣ n) (hz : (∏ p ∈ S, p) ≤ z)
    (hcard : (intervalDivisors n y z).card = 11) : S.card ≤ 3 := by
  have h := subproducts_card_le_interval hn hprime hdiv hz
  rw [hcard] at h
  by_contra! hge
  have h' : (2 : ℕ) ^ 4 ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The factor `c` is invisible below `z` if each of its nontrivial
divisors is larger than `z`. -/
theorem remove_large_factor {a c y z : ℕ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hlarge : ∀ d, d ∣ c → d ≠ 1 → z < d) :
    intervalDivisors (a*c) y z = intervalDivisors a y z := by
  ext d
  simp only [intervalDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩, hyl, hzl⟩
    obtain ⟨e,f,he,hf,rfl⟩ := Nat.dvd_mul.mp hd
    have hh : f = 1 := by
      by_contra hf'
      have h := hlarge f hf hf'
      have hh := Nat.le_of_dvd (by omega : 0 < e*f) (Nat.dvd_mul_left f e)
      omega
    simpa [hh] using And.intro (And.intro he ha) (And.intro hyl hzl)
  · rintro ⟨⟨hd,_⟩, hy, hz⟩
    exact ⟨⟨hd.trans (Nat.dvd_mul_right a c),mul_ne_zero ha hc⟩,hy,hz⟩

/-- If the entire coprime block lies below `z`, every non-unit divisor of
the second factor admits every divisor of the first factor. The unit
layer contributes precisely the divisors of the first factor above `y`. -/
theorem completeBlock_card {a b y z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) (hblock : a*b ≤ z)
    (hbLarge : ∀ d, d ∣ b → d ≠ 1 → y < d) :
    (intervalDivisors (a*b) y z).card =
      (b.divisors.card - 1) * a.divisors.card +
      (a.divisors.filter (fun d => y < d)).card := by
  classical
  let A := a.divisors
  let B := b.divisors
  let A' := A.filter (fun d => y < d)
  let T := (A ×ˢ B.erase 1) ∪ (A' ×ˢ {1})
  let f : ℕ × ℕ → ℕ := fun ij => ij.1 * ij.2
  have oneB : 1 ∈ B := Nat.mem_divisors.mpr ⟨one_dvd _, hb⟩
  have hsub : T ⊆ A ×ˢ B := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨h₁,h₂⟩ := mem_product.mp h
      exact mem_product.mpr ⟨h₁,(mem_erase.mp h₂).2⟩
    · obtain ⟨h₁,h₂⟩ := mem_product.mp h
      exact mem_product.mpr ⟨(mem_filter.mp h₁).1, (mem_singleton.mp h₂).symm ▸ oneB⟩
  have inj : Set.InjOn f (↑T : Set (ℕ × ℕ)) := fun _ h _ h' =>
    hab.mul_injOn_divisors (hsub h) (hsub h')
  have deq : intervalDivisors (a*b) y z = T.image f := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd0,hy,_⟩ := mem_filter.mp hd
      obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hd0
      obtain ⟨e,g,he,hg,rfl⟩ := Nat.dvd_mul.mp hd
      have hA : e ∈ A := Nat.mem_divisors.mpr ⟨he,ha⟩
      have hB : g ∈ B := Nat.mem_divisors.mpr ⟨hg,hb⟩
      refine mem_image.mpr ⟨(e,g), ?_, rfl⟩
      by_cases hg1 : g = 1
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hA,by simpa [hg1] using hy⟩,
          mem_singleton.mpr hg1⟩)
      · exact mem_union_left _ (mem_product.mpr ⟨hA,mem_erase.mpr ⟨hg1,hB⟩⟩)
    · intro hd
      obtain ⟨⟨e,g⟩,hmem,rfl⟩ := mem_image.mp hd
      obtain ⟨hA,hB⟩ := mem_product.mp (hsub hmem)
      have hdvd := Nat.mul_dvd_mul (Nat.mem_divisors.mp hA).1 (Nat.mem_divisors.mp hB).1
      have hzg : f (e,g) ≤ z := (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha)
        (Nat.pos_of_ne_zero hb)) hdvd).trans hblock
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,mul_ne_zero ha hb⟩, ?_, hzg⟩
      rcases mem_union.mp hmem with hg | hg
      · have hy := hbLarge g (Nat.mem_divisors.mp hB).1 (mem_erase.mp (mem_product.mp hg).2).1
        have hprod : 0 < e*g := Nat.pos_of_dvd_of_pos hdvd
          (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
        exact hy.trans_le (Nat.le_of_dvd hprod (Nat.dvd_mul_left g e))
      · obtain ⟨h₁,h₂⟩ := mem_product.mp hg
        have hg1 : g = 1 := mem_singleton.mp h₂
        simpa [f,hg1] using (mem_filter.mp h₁).2
  have disj : Disjoint (A ×ˢ B.erase 1) (A' ×ˢ ({1} : Finset ℕ)) := by
    refine disjoint_left.mpr ?_
    intro t h₁ h₂
    exact (mem_erase.mp (mem_product.mp h₁).2).1 (mem_singleton.mp (mem_product.mp h₂).2)
  rw [deq, card_image_of_injOn inj]
  change ((A ×ˢ B.erase 1) ∪ (A' ×ˢ {1})).card = _
  rw [card_union_of_disjoint disj, card_product, card_product, card_erase_of_mem oneB]
  simp [A,B,A',mul_comm]

private theorem prime_sq_of_card_three {a : ℕ} (ha : a ≠ 0)
    (ht : a.divisors.card = 3) : ∃ p, p.Prime ∧ p ∣ a ∧ a = p ^ 2 := by
  have ha1 : a ≠ 1 := by
    intro h
    simp [h] at ht
  have hnp : ¬ a.Prime := by
    intro hp
    rw [hp.divisors] at ht
    simp [hp.ne_one.symm] at ht
  let p := a.minFac
  have hp := Nat.minFac_prime ha1
  have hp_d := Nat.minFac_dvd a
  have hp_lt : p < a := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
  have hp1 : 1 < p := hp.one_lt
  let S : Finset ℕ := {1,p,a}
  have sub : S ⊆ a.divisors := by
    intro d hd
    apply Nat.mem_divisors.mpr
    simp only [S, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _,ha⟩
    · exact ⟨hp_d,ha⟩
    · exact ⟨dvd_refl _,ha⟩
  have cardS : S.card = 3 := by
    simp [S, card_insert_of_notMem, ne_of_lt hp1, ne_of_lt hp_lt, show 1 ≠ a by omega]
  have eqS := eq_of_subset_of_card_le sub (by omega : a.divisors.card ≤ S.card)
  obtain ⟨q,hq⟩ := hp_d
  have qdvd : q ∣ a := ⟨p,by simpa [mul_comm] using hq⟩
  have hq₁ : q ≠ 1 := by
    intro h
    simp [h] at hq
    omega
  have hqa : q ≠ a := by
    intro h
    have eq : a = p * a := hq.trans (congrArg (fun q => p*q) h)
    have H : a < p * a := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp1 (Nat.pos_of_ne_zero ha)
    exact (ne_of_lt H) eq
  have hqm : q ∈ S := eqS ▸ Nat.mem_divisors.mpr ⟨qdvd,ha⟩
  have hqp : q = p := by
    simpa [S,hq₁,hqa] using hqm
  refine ⟨p,hp,⟨q,hq⟩,?_⟩
  simpa [pow_two,hqp] using hq

/-- Eleven divisors cannot arise from a complete block with two or more
distinct primes in the second factor. The assumption on its divisor count
is the squarefree divisor-count identity for those primes. -/
theorem eleven_completeBlock_small {a b y z l : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : 1 ≤ y) (hab : a.Coprime b) (hblock : a*b ≤ z)
    (hsmall : ∀ p, p.Prime → p ∣ a → p ≤ y)
    (hbLarge : ∀ d, d ∣ b → d ≠ 1 → y < d)
    (hc : b.divisors.card = 2 ^ l)
    (h11 : (intervalDivisors (a*b) y z).card = 11) : l ≤ 1 := by
  let A := a.divisors
  let K := A.filter (fun d => y < d)
  have h1 : 1 ∈ A := Nat.mem_divisors.mpr ⟨one_dvd _,ha⟩
  have hApos : 0 < A.card := card_pos.mpr ⟨1,h1⟩
  have hKa : K.card ≤ A.card - 1 := by
    rw [← card_erase_of_mem h1]
    refine card_le_card ?_
    intro d hd
    obtain ⟨hd,hy'⟩ := mem_filter.mp hd
    exact mem_erase.mpr ⟨by omega,hd⟩
  rw [completeBlock_card ha hb hab hblock hbLarge, hc] at h11
  change (2^l - 1) * A.card + K.card = 11 at h11
  by_contra! h
  have hl4 : l < 4 := by
    by_contra! h4
    have hp : (2 : ℕ)^4 ≤ 2^l := Nat.pow_le_pow_right (by decide) h4
    have prod_le := Nat.mul_le_mul (show 15 ≤ 2^l - 1 by omega) hApos
    omega
  have hL : l = 2 ∨ l = 3 := by omega
  rcases hL with rfl | rfl
  · norm_num at h11
    have ht : A.card = 3 := by omega
    obtain ⟨p,hp,hpd,rfl⟩ := prime_sq_of_card_three ha ht
    have hpy := hsmall p hp hpd
    have hK : K ⊆ {p^2} := by
      intro d hd
      obtain ⟨hm,hgt⟩ := mem_filter.mp hd
      have m : d ∈ (p^2).divisors := hm
      rw [hp.divisors_sq] at m
      simp only [mem_insert, mem_singleton] at m
      rcases m with rfl | rfl | rfl
      · exact mem_singleton_self _
      · omega
      · omega
    have := card_le_card hK
    rw [card_singleton] at this
    omega
  · norm_num at h11
    omega

private theorem exists_subproduct_of_dvd {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) {d : ℕ} (hd : d ∣ ∏ p ∈ S,p) :
    ∃ U ⊆ S, ∏ p ∈ U,p = d := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
      simp only [prod_empty, Nat.dvd_one] at hd
      exact ⟨∅, Subset.rfl, by simp [hd]⟩
  | @insert p S hpS IH =>
      have pPrime := hprime p (mem_insert_self _ _)
      rw [prod_insert hpS] at hd
      obtain ⟨e,g,he,hg,heq⟩ := Nat.dvd_mul.mp hd
      obtain ⟨U,hUS,hUd⟩ := IH (fun q hq => hprime q (mem_insert_of_mem hq)) hg
      rcases (Nat.dvd_prime pPrime).mp he with rfl | rfl
      · exact ⟨U,hUS.trans (subset_insert _ _),by simpa [hUd] using heq⟩
      · exact ⟨insert e U, insert_subset_insert _ hUS, by
          rw [prod_insert (fun h => hpS (hUS h)),hUd,heq]⟩

/-- A squarefree product of distinct primes has one divisor for each subset. -/
theorem squarefreeProduct_divisors_card {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S,p).divisors.card = 2 ^ S.card := by
  let f : Finset ℕ → ℕ := fun U => ∏ p ∈ U,p
  have inj : Set.InjOn f (↑S.powerset : Set (Finset ℕ)) := by
    intro U hU V hV hh
    have hu := mem_powerset.mp hU
    have hv := mem_powerset.mp hV
    ext p
    have go (X Y : Finset ℕ) (hx : X ⊆ S) (hy : Y ⊆ S) (he : f X = f Y) (hp : p ∈ X) :
        p ∈ Y := by
      have hdvd : p ∣ f X := dvd_prod_of_mem id hp
      rw [he] at hdvd
      exact mem_of_prime_dvd_product (fun q hq => hprime q (hy hq)) (hprime p (hx hp)) hdvd
    exact ⟨go U V hu hv hh,go V U hv hu hh.symm⟩
  have eq : (∏ p ∈ S,p).divisors = S.powerset.image f := by
    ext d
    constructor
    · intro hd
      obtain ⟨U,hUS,he⟩ := exists_subproduct_of_dvd hprime (Nat.mem_divisors.mp hd).1
      exact mem_image.mpr ⟨U, mem_powerset.mpr hUS,he⟩
    · intro hd
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset U S id (mem_powerset.mp hU),
        ne_of_gt (prod_pos fun p hp => (hprime p hp).pos)⟩
  rw [eq,card_image_of_injOn inj,card_powerset]

/-- The manuscript's complete-block exclusion, with the divisor-count
identity derived from the actual prime factors. -/
theorem eleven_completeBlock_primeProduct {a y z : ℕ} {S : Finset ℕ}
    (ha : a ≠ 0) (hy : 1 ≤ y) (hprime : ∀ p ∈ S, p.Prime ∧ y < p)
    (hab : a.Coprime (∏ p ∈ S,p)) (hblock : a*(∏ p ∈ S,p) ≤ z)
    (hsmall : ∀ p, p.Prime → p ∣ a → p ≤ y)
    (h11 : (intervalDivisors (a*(∏ p ∈ S,p)) y z).card = 11) : S.card ≤ 1 := by
  have hp0 : 0 < ∏ p ∈ S,p := prod_pos fun p hp => (hprime p hp).1.pos
  refine eleven_completeBlock_small ha (ne_of_gt hp0) hy hab hblock hsmall ?_ ?_ h11
  · intro d hd hd1
    have hdp := Nat.minFac_prime hd1
    have hmem := mem_of_prime_dvd_product (fun p hp => (hprime p hp).1) hdp
      ((Nat.minFac_dvd d).trans hd)
    exact (hprime _ hmem).2.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hp0) (Nat.minFac_dvd d))
  · exact squarefreeProduct_divisors_card fun p hp => (hprime p hp).1

/-- The extra primes at the smaller endpoint each give a disjoint whole
layer of divisors, provided their products fit below the interval ceiling. -/
theorem layers_card_le_interval {a b n y z : ℕ} (hn : n ≠ 0)
    (hab : a.Coprime b) (hdvd : a*b ∣ n) (B : Finset ℕ)
    (hB : B ⊆ b.divisors) (hrange : ∀ p ∈ B, y < p ∧ a*p ≤ z) :
    a.divisors.card * B.card ≤ (intervalDivisors n y z).card := by
  let T := a.divisors ×ˢ B
  let f : ℕ × ℕ → ℕ := fun ij => ij.1 * ij.2
  have sub : T ⊆ a.divisors ×ˢ b.divisors := by
    intro t ht
    obtain ⟨hl,hr⟩ := mem_product.mp ht
    exact mem_product.mpr ⟨hl,hB hr⟩
  have inj : Set.InjOn f (↑T : Set (ℕ × ℕ)) :=
    fun _ h _ h' => hab.mul_injOn_divisors (sub h) (sub h')
  have he : T.card = a.divisors.card * B.card := card_product _ _
  rw [← he, ← card_image_of_injOn inj]
  refine card_le_card ?_
  intro n' hn'
  obtain ⟨⟨d,p⟩,ht,rfl⟩ := mem_image.mp hn'
  obtain ⟨hda,hpB⟩ := mem_product.mp ht
  obtain ⟨hd,ha⟩ := Nat.mem_divisors.mp hda
  have pd := (Nat.mem_divisors.mp (hB hpB)).1
  have ha0 := Nat.pos_of_ne_zero ha
  have dp := (Nat.mul_dvd_mul hd pd).trans hdvd
  have dp0 := Nat.pos_of_dvd_of_pos dp (Nat.pos_of_ne_zero hn)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dp,hn⟩,
    (hrange p hpB).1.trans_le (Nat.le_of_dvd dp0 (Nat.dvd_mul_left p d)),
    ((Nat.mul_le_mul_right p (Nat.le_of_dvd ha0 hd))).trans (hrange p hpB).2⟩

/-- The twelve-divisor contradiction at the smaller endpoint:
two small primes and three large layers cannot occur together. -/
theorem eleven_twoSmall_atMostTwoLayers {S B : Finset ℕ} {b n y z : ℕ}
    (hn : n ≠ 0) (hS : S.card = 2) (hprime : ∀ p ∈ S, p.Prime)
    (hab : (∏ p ∈ S,p).Coprime b) (hdvd : (∏ p ∈ S,p)*b ∣ n)
    (hB : B ⊆ b.divisors) (hrange : ∀ p ∈ B, y < p ∧ (∏ q ∈ S,q)*p ≤ z)
    (h11 : (intervalDivisors n y z).card = 11) : B.card ≤ 2 := by
  have h := layers_card_le_interval hn hab hdvd B hB hrange
  rw [squarefreeProduct_divisors_card hprime, hS, h11] at h
  norm_num at h
  omega

#print axioms subproducts_card_le_interval
#print axioms atMostThreeSmallPrimes
#print axioms completeBlock_card
#print axioms eleven_completeBlock_primeProduct
#print axioms eleven_twoSmall_atMostTwoLayers
end KiwiLean.P11a
