import RepresentationSeries
import Mathlib.RingTheory.PowerSeries.Expand
namespace KiwiLean.P3a
open scoped BigOperators
open Finset

noncomputable def truncNumerator (P : PowerSeries ℤ) (N : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (N+1), Polynomial.monomial n (PowerSeries.coeff n ((1-PowerSeries.X)*P))

theorem numerator_coeff_zero (P : PowerSeries ℤ) :
    PowerSeries.coeff 0 ((1-PowerSeries.X)*P)=PowerSeries.coeff 0 P := by
  simp [sub_mul]

theorem numerator_coeff_succ (P : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n+1) ((1-PowerSeries.X)*P)=
        PowerSeries.coeff (n+1) P-PowerSeries.coeff n P := by
  simp [sub_mul,PowerSeries.coeff_succ_X_mul]

theorem numerator_eval_one (P : PowerSeries ℤ) (N : ℕ) :
    (truncNumerator P N).eval 1=PowerSeries.coeff N P := by
  induction N with
  | zero => simp [truncNumerator,numerator_coeff_zero]
  | succ n ih =>
    unfold truncNumerator at ih ⊢
    rw [Finset.sum_range_succ,Polynomial.eval_add,ih,Polynomial.eval_monomial,
      one_pow,mul_one,numerator_coeff_succ]
    ring

theorem numerator_eq_of_eventual_coeff (P : PowerSeries ℤ) (N : ℕ) (c : ℤ)
    (h : ∀ n≥N,PowerSeries.coeff n P=c) :
    (1-PowerSeries.X)*P=(truncNumerator P N : PowerSeries ℤ) ∧ (truncNumerator P N).eval 1=c := by
  refine ⟨?_,(numerator_eval_one P N).trans (h N le_rfl)⟩
  ext n
  rw [Polynomial.coeff_coe]
  unfold truncNumerator
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases hn : n<N+1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      exact ite_eq_right hbn
    · exact fun h0=>(h0 (Finset.mem_range.mpr hn)).elim
  · have H : (∑ b ∈ range (N + 1), if b = n then PowerSeries.coeff b ((1 - PowerSeries.X) * P) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have ne : b≠n := fun e=>hn (e ▸ Finset.mem_range.mp hb)
      exact ite_eq_right ne
    rw [H]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [numerator_coeff_succ,h _ (by omega),h _ (by omega),sub_self]

theorem exact_ordered_weighted_rational_product {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (N C : ℕ) (h : ∀ n≥N,repCount w A n=C) :
    ∃ Q : Polynomial ℤ, Q.eval 1=(C:ℤ) ∧
      (1-PowerSeries.X)*
        (PowerSeries.map (Nat.castRingHom ℤ) (∏ i, weightedSetSeries A (w i))) =
        (Q : PowerSeries ℤ) := by
  let P := PowerSeries.map (Nat.castRingHom ℤ) (∏ i, weightedSetSeries A (w i))
  have hp (n : ℕ) (hn : N≤n) : PowerSeries.coeff n P=(C:ℤ) := by
    simp only [P,PowerSeries.coeff_map,weighted_series_coeff_eq_repCount hw,h n hn]
    rfl
  have K := numerator_eq_of_eventual_coeff P N (C:ℤ) hp
  exact ⟨truncNumerator P N,K.2,K.1⟩

noncomputable def characteristicSeries (A : Set ℕ) : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk (fun n=>if n∈A then 1 else 0)

theorem weighted_series_as_expand (A : Set ℕ) (k : ℕ) (hk : k≠0) :
    PowerSeries.map (Nat.castRingHom ℤ) (weightedSetSeries A k) =
      PowerSeries.expand k hk (characteristicSeries A) := by
  classical
  ext n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_expand]
  simp only [weightedSetSeries,characteristicSeries,PowerSeries.coeff_mk]
  by_cases h : k∣n
  · have eq : (∃ a∈A,k*a=n) ↔ n/k∈A := by
      constructor
      · rintro ⟨a,ha,e⟩
        rw [←e,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
        exact ha
      · intro hm
        exact ⟨n/k,hm,by rw [Nat.mul_comm,Nat.div_mul_cancel h]⟩
    rw [ite_eq_left h,eq]
    split <;> simp
  · have e : ¬∃ a∈A,k*a=n := fun H=>h ⟨H.choose,H.choose_spec.2.symm⟩
    rw [ite_eq_right h,ite_eq_right e,map_zero]

theorem exact_weighted_product_of_eventual_constancy {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (N C : ℕ) (h : ∀ n≥N,repCount w A n=C) :
    ∃ Q : Polynomial ℤ, Q.eval 1=(C:ℤ) ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
        (Q : PowerSeries ℤ) := by
  obtain ⟨Q,hQ,hP⟩ := exact_ordered_weighted_rational_product hw A N C h
  refine ⟨Q,hQ,?_⟩
  rw [map_prod] at hP
  have E : (∏ i,PowerSeries.map (Nat.castRingHom ℤ) (weightedSetSeries A (w i))) =
      ∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A) :=
    Finset.prod_congr rfl (fun i _=>weighted_series_as_expand A (w i) (hw i).ne')
  rwa [E] at hP

#print axioms exact_weighted_product_of_eventual_constancy
end KiwiLean.P3a
