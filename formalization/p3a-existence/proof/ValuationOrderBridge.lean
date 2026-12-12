import RadialOrderProfile
import EulerValuationCoordinates
import ClippedTailBridge
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem valuationProduct_vector_self (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (v : S→ℕ) : valuationVector S (valuationProduct S v) = v := by
  classical
  funext p
  simp [valuationVector,factorization_valuationProduct S hS v,p.2]

theorem valuationProduct_primeFactors (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (v : S→ℕ) : (valuationProduct S v).primeFactors ⊆ S := by
  classical
  intro p hp
  by_contra ht
  have H : (valuationProduct S v).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [factorization_valuationProduct S hS v, dite_eq_right ht] at H
  exact H rfl

theorem valuationProduct_dvd_iff (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (v : S→ℕ) {n : ℕ} (hn : 0<n) :
    valuationProduct S v ∣ n ↔ v ≤ valuationVector S n := by
  classical
  rw [← Nat.factorization_le_iff_dvd (valuationProduct_pos S hS v).ne' hn.ne']
  constructor
  · intro H p
    have Hp := H p.val
    rw [factorization_valuationProduct S hS v, dite_eq_left p.2] at Hp
    exact Hp
  · intro H p
    by_cases hp : p∈S
    · rw [factorization_valuationProduct S hS v, dite_eq_left hp]
      exact H ⟨p,hp⟩
    · rw [factorization_valuationProduct S hS v, dite_eq_right hp]
      exact Nat.zero_le _

theorem valuationProduct_div_gcd (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (v : S→ℕ) {k : ℕ} (hk : 0<k) :
    valuationProduct S v / (valuationProduct S v).gcd k =
      valuationProduct S (v - valuationVector S k) := by
  classical
  let n := valuationProduct S v
  let m := n / n.gcd k
  have hn : 0<n := valuationProduct_pos S hS v
  have hg : n.gcd k ∣ n := Nat.gcd_dvd_left _ _
  have hm : 0<m := Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)
  have he (p : ℕ) : m.factorization p = n.factorization p - min (n.factorization p) (k.factorization p) := by
    rw [Nat.factorization_div hg, Finsupp.tsub_apply, Nat.factorization_gcd hn.ne' hk.ne', Finsupp.inf_apply]
  have hms : m.primeFactors ⊆ S := by
    intro p hp
    by_contra ht
    have H : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have h0 : n.factorization p = 0 := by
      change (valuationProduct S v).factorization p = 0
      rw [factorization_valuationProduct S hS v,dite_eq_right ht]
    rw [he p,h0,zero_tsub] at H
    exact H rfl
  change m = _
  rw [←valuationProduct_vector S hm.ne' hms]
  congr 1
  funext p
  change m.factorization p.val = v p - k.factorization p.val
  rw [he]
  have h := congrFun (valuationProduct_vector_self S hS v) p
  change n.factorization p.val = v p at h
  rw [h]
  omega

theorem radial_order_on_valuation_lattice {ι : Type*} [Fintype ι]
    (w : ι→ℕ) (hw : ∀ i, 0<w i) (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (f : ℕ→ℝ) (h : ∀ n>0, (∑ i,f (n/n.gcd (w i))) =
      ((E.map (fun a => if n∣a.1 then a.2 else 0)).sum:ℝ)) :
    ∀ v : S→ℕ, (∑ i,clippedShift (valuationVector S (w i)) (fun v => f (valuationProduct S v)) v) =
      ((E.map (fun a => if v≤valuationVector S a.1 then a.2 else 0)).sum:ℝ) := by
  classical
  intro v
  have H := h _ (valuationProduct_pos S hS v)
  simp_rw [valuationProduct_div_gcd S hS v (hw _)] at H
  unfold clippedShift
  rw [H]
  apply congrArg (fun T : Multiset ℝ => T.sum)
  apply Multiset.map_congr rfl
  intro a ha
  have h := valuationProduct_dvd_iff S hS v (hE a ha)
  by_cases hd : v≤valuationVector S a.1
  · rw [ite_eq_left hd,ite_eq_left (h.mpr hd)]
  · rw [ite_eq_right hd,ite_eq_right (fun H => hd (h.mp H))]

#print axioms radial_order_on_valuation_lattice
end KiwiLean.P3a
