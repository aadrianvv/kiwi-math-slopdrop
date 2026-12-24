import FormalEulerRatioProduct

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

def eulerPacketOrderPower (L : Multiset (ℕ×ℤ)) (neg : Bool) (n : ℕ) : ℕ :=
  (L.map (fun a => if n∣a.1 then (if neg then -a.2 else a.2).toNat else 0)).sum

theorem packetPolynomial_cyclotomic_pow (a : ℕ×ℤ) (ha : 0<a.1)
    (D : Finset ℕ) (hD : a.1.divisors⊆D) (neg : Bool) :
    packetPolynomial a neg =
      ∏ n∈D, (normalizedCyclotomic n) ^
        (if n∣a.1 then (if neg then -a.2 else a.2).toNat else 0) := by
  classical
  rw [packetPolynomial,←normalizedCyclotomic_prod_divisors _ ha,←Finset.prod_pow]
  symm
  have H (n : ℕ) (hn : n∈a.1.divisors) : n∣a.1 :=
    (Nat.mem_divisors.mp hn).1
  calc
    _ = ∏ n∈a.1.divisors, (normalizedCyclotomic n) ^
        (if n∣a.1 then (if neg then -a.2 else a.2).toNat else 0) := by
      symm
      apply Finset.prod_subset hD
      intro n _ hn
      rw [ite_eq_right (fun h => hn (Nat.mem_divisors.mpr ⟨h,ha.ne'⟩)),pow_zero]
    _ = _ := Finset.prod_congr rfl fun n hn => by rw [ite_eq_left (H n hn)]

theorem eulerPacketPolynomial_prod_cyclotomics (L : Multiset (ℕ×ℤ))
    (hL : ∀ a∈L,0<a.1) (D : Finset ℕ) (hD : ∀ a∈L,a.1.divisors⊆D) (neg : Bool) :
    (L.map (packetPolynomial · neg)).prod =
      ∏ n∈D,(normalizedCyclotomic n)^(eulerPacketOrderPower L neg n) := by
  classical
  induction L using Multiset.induction_on with
  | empty => simp [eulerPacketOrderPower]
  | cons a M ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,
      packetPolynomial_cyclotomic_pow a (hL a (Multiset.mem_cons_self _ _))
        D (hD a (Multiset.mem_cons_self _ _)) neg,
      ih (fun b hb => hL b (Multiset.mem_cons_of_mem hb)) (fun b hb => hD b (Multiset.mem_cons_of_mem hb)),
      ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n _
    rw [←pow_add]
    simp [eulerPacketOrderPower]

theorem eulerPacket_signedOrder (L : Multiset (ℕ×ℤ)) (n : ℕ) :
    ((eulerPacketOrderPower L false n:ℕ):ℤ) - (eulerPacketOrderPower L true n:ℕ) =
      (L.map (fun a => if n∣a.1 then a.2 else 0)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [eulerPacketOrderPower]
  | cons a L ih =>
    simp only [eulerPacketOrderPower,Multiset.map_cons,Multiset.sum_cons,Bool.false_eq_true,
      ite_true,ite_false,Nat.cast_add] at *
    by_cases h : n∣a.1 <;> simp only [h,ite_true,ite_false,Nat.cast_zero] <;> omega

/-- Cancel the common cyclotomic factors explicitly. If a root order has
zero signed exponent, neither reduced factor retains that root order. -/
theorem finite_euler_ratio_reduced_cyclotomic_factors (L : Multiset (ℕ×ℤ))
    (hL : ∀ a∈L,0<a.1) :
    ∃ (D : Finset ℕ) (N Q Z : ℤ[X]) (f g : ℕ→ℕ),
      (∀ n∈D,0<n) ∧
      (L.map (packetPolynomial · false)).prod=Z*N ∧
      (L.map (packetPolynomial · true)).prod=Z*Q ∧
      N=∏ n∈D,(normalizedCyclotomic n)^(f n) ∧
      Q=∏ n∈D,(normalizedCyclotomic n)^(g n) ∧ Z≠0 ∧
      (∀ n, (L.map (fun a => if n∣a.1 then a.2 else 0)).sum=0 → f n=0 ∧ g n=0) := by
  classical
  let D := L.toFinset.biUnion fun a => a.1.divisors
  have hD (a : ℕ×ℤ) (ha : a∈L) : a.1.divisors⊆D :=
    fun d hd => Finset.mem_biUnion.mpr ⟨a,Multiset.mem_toFinset.mpr ha,hd⟩
  have hDpos (n : ℕ) (hn : n∈D) : 0<n := by
    obtain ⟨a,_,hn⟩ := Finset.mem_biUnion.mp hn
    exact Nat.pos_of_mem_divisors hn
  let p n := eulerPacketOrderPower L false n
  let q n := eulerPacketOrderPower L true n
  let Z := ∏ n∈D, (normalizedCyclotomic n)^(min (p n) (q n))
  let f n := p n-q n
  let g n := q n-p n
  refine ⟨D,_,_,Z,f,g,hDpos,?_,?_,rfl,rfl,?_,?_⟩
  · rw [eulerPacketPolynomial_prod_cyclotomics L hL D hD false,show Z = _ from rfl,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n _
    rw [←pow_add]
    congr 1
    change p n = min (p n) (q n)+(p n-q n)
    omega
  · rw [eulerPacketPolynomial_prod_cyclotomics L hL D hD true,show Z = _ from rfl,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n _
    rw [←pow_add]
    congr 1
    change q n = min (p n) (q n)+(q n-p n)
    omega
  · unfold Z
    apply Finset.prod_ne_zero_iff.mpr
    intro n hn
    apply pow_ne_zero
    intro he
    have H := normalizedCyclotomic_coeff_zero n (hDpos n hn)
    rw [he,Polynomial.coeff_zero] at H
    exact zero_ne_one H
  · intro n hn
    have H := eulerPacket_signedOrder L n
    rw [hn] at H
    change (p n:ℤ)-(q n:ℤ)=0 at H
    have he : p n=q n := by omega
    simp [f,g,he]

#print axioms finite_euler_ratio_reduced_cyclotomic_factors
end KiwiLean.P3a
