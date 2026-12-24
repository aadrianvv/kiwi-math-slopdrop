import RationalProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace KiwiLean.P3a
open scoped BigOperators
open Finset.Nat

noncomputable def evalTerm (P : PowerSeries ℤ) (z : ℂ) (n : ℕ) : ℂ :=
  ((PowerSeries.coeff n P : ℤ) : ℂ)*z^n

noncomputable def evalAbsSeries (P : PowerSeries ℤ) (z : ℂ) : ℂ :=
  ∑' n, evalTerm P z n

theorem evalTerm_mul (P Q : PowerSeries ℤ) (z : ℂ) (n : ℕ) :
    evalTerm (P*Q) z n =
      ∑ ij ∈ Finset.antidiagonal n, evalTerm P z ij.1 * evalTerm Q z ij.2 := by
  unfold evalTerm
  rw [PowerSeries.coeff_mul,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have h : ij.1+ij.2=n := by simpa using hij
  rw [Int.cast_mul,←h,pow_add]
  ring

theorem evalAbsSeries_mul (P Q : PowerSeries ℤ) (z : ℂ)
    (hp : Summable (fun n=>‖evalTerm P z n‖))
    (hq : Summable (fun n=>‖evalTerm Q z n‖)) :
    Summable (fun n=>‖evalTerm (P*Q) z n‖) ∧
      evalAbsSeries (P*Q) z=evalAbsSeries P z*evalAbsSeries Q z := by
  have E := fun n=>evalTerm_mul P Q z n
  refine ⟨?_,?_⟩
  · simpa only [E] using summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq
  · unfold evalAbsSeries
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq]
    exact tsum_congr E

theorem evalTerm_expand_characteristic_summable (A : Set ℕ) (k : ℕ) (hk : k≠0) (z : ℂ)
    (hz : ‖z‖<1) :
    Summable (fun n=>‖evalTerm (PowerSeries.expand k hk (characteristicSeries A)) z n‖) := by
  classical
  have s := summable_norm_geometric_of_norm_lt_one hz
  refine s.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_ )
  unfold evalTerm
  rw [PowerSeries.coeff_expand]
  simp only [characteristicSeries,PowerSeries.coeff_mk]
  split <;> try split <;> norm_num
  simpa only [Int.cast_zero,zero_mul,norm_zero] using (norm_nonneg (z^n))

theorem evalAbsSeries_poly (Q : Polynomial ℤ) (z : ℂ) :
    Summable (fun n=>‖evalTerm (Q : PowerSeries ℤ) z n‖) ∧
      evalAbsSeries (Q : PowerSeries ℤ) z=Q.eval₂ (Int.castRingHom ℂ) z := by
  have vanish (n : ℕ) (h : n∉Finset.range (Q.natDegree+1)) :
      evalTerm (Q : PowerSeries ℤ) z n=0 := by
    have H : Q.natDegree<n := by rw [Finset.mem_range] at h; omega
    unfold evalTerm
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt H,Int.cast_zero,zero_mul]
  refine ⟨summable_of_ne_finset_zero (s:=Finset.range (Q.natDegree+1))
    (fun n hn=>by rw [vanish n hn,norm_zero]),?_⟩
  rw [evalAbsSeries,tsum_eq_sum (s:=Finset.range (Q.natDegree+1)) vanish,
    Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  unfold evalTerm
  rw [Polynomial.coeff_coe]
  rfl

theorem evalAbsSeries_prod {ι : Type*} (P : ι→PowerSeries ℤ) (s : Finset ι) (z : ℂ)
    (h : ∀ i∈s,Summable (fun n=>‖evalTerm (P i) z n‖)) :
    Summable (fun n=>‖evalTerm (∏ i∈s,P i) z n‖) ∧
      evalAbsSeries (∏ i∈s,P i) z = ∏ i∈s,evalAbsSeries (P i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    simpa only [Polynomial.coe_one,Polynomial.eval₂_one] using evalAbsSeries_poly (1:Polynomial ℤ) z
  | insert i s hi ih =>
    have K := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have L := evalAbsSeries_mul (P i) (∏ j∈s,P j) z (h i (Finset.mem_insert_self _ _)) K.1
    exact ⟨L.1,L.2.trans (congrArg (evalAbsSeries (P i) z * ·) K.2)⟩

theorem evalAbsSeries_expand (P : PowerSeries ℤ) (k : ℕ) (hk : k≠0) (z : ℂ) :
    evalAbsSeries (PowerSeries.expand k hk P) z=evalAbsSeries P (z^k) := by
  let f (n : ℕ) := k*n
  have inj : Function.Injective f := fun _ _ h=>Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  let e := Equiv.ofInjective f inj
  let T (n : ℕ) := evalTerm (PowerSeries.expand k hk P) z n
  have ht (x : ℕ) (hx : x∉Set.range f) : T x=0 := by
    have nd : ¬k∣x := fun ⟨n,hn⟩=>hx ⟨n,hn.symm⟩
    unfold T evalTerm
    rw [PowerSeries.coeff_expand_of_not_dvd k hk P nd,Int.cast_zero,zero_mul]
  have evalEq (n : ℕ) : T (e n)=evalTerm P (z^k) n := by
    change evalTerm (PowerSeries.expand k hk P) z (k*n)=evalTerm P (z^k) n
    unfold evalTerm
    rw [PowerSeries.coeff_expand_mul,pow_mul]
  calc
    _ = ∑' x : Set.range f,T x := (tsum_subtype_eq_of_support_subset (fun x hx=>by
      by_contra hb
      exact hx (ht x hb))).symm
    _ = ∑' n,T (e n) := (e.tsum_eq (fun x : Set.range f=>T x)).symm
    _ = _ := tsum_congr evalEq

theorem exact_weighted_analytic_product {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (N C : ℕ) (h : ∀ n≥N,repCount w A n=C) :
    ∃ Q : Polynomial ℤ, Q.eval 1=(C:ℤ) ∧
      ∀ z : ℂ, ‖z‖<1 →
        (1-z)*(∏ i,evalAbsSeries (characteristicSeries A) (z^(w i))) =
        Q.eval₂ (Int.castRingHom ℂ) z := by
  obtain ⟨Q,hQ,hP⟩ := exact_weighted_product_of_eventual_constancy hw A N C h
  refine ⟨Q,hQ,fun z hz=>?_⟩
  let P (i : ι) := PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)
  have H := evalAbsSeries_prod P Finset.univ z
    (fun i _=>evalTerm_expand_characteristic_summable A (w i) (hw i).ne' z hz)
  have B := evalAbsSeries_poly ((1-Polynomial.X):Polynomial ℤ) z
  have eq : (((1-Polynomial.X):Polynomial ℤ):PowerSeries ℤ)=1-PowerSeries.X := by simp
  rw [eq] at B
  have B' : evalAbsSeries (1-PowerSeries.X) z=1-z := by simpa using B.2
  have L := (evalAbsSeries_mul (1-PowerSeries.X) (∏ i,P i) z B.1 H.1).2
  change (1-PowerSeries.X)*(∏ i,P i)=(Q:PowerSeries ℤ) at hP
  rw [hP,(evalAbsSeries_poly Q z).2,B',H.2] at L
  simp only [P,evalAbsSeries_expand] at L
  exact L.symm

#print axioms evalAbsSeries_mul
#print axioms evalTerm_expand_characteristic_summable
#print axioms exact_weighted_analytic_product
end KiwiLean.P3a
