import P3aOnsetNumeratorDegree
import Mathlib.Data.Fintype.BigOperators

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

theorem repCount_le_box {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (A : Set ℕ) (n : ℕ) :
    repCount w A n ≤ (n+1)^Fintype.card ι := by
  classical
  let f (x : Rep w A n) (i : ι) : Fin (n+1) := ⟨x.val i,by
    have H := Finset.single_le_sum (f := fun i => w i*x.val i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [x.property.2] at H
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (hw i)).trans H)⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun he i)
  simpa only [repCount,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
    (Nat.card_le_card_of_injective f hf)

abbrev OnsetPrefix (d N : ℕ) := Fin (N+1) → Fin ((N+1)^d+1)

/-- Form the numerator by taking consecutive differences of the bounded
integer prefix, with the coefficient before index zero equal to zero. -/
def onsetPrefixCoefficient (d N : ℕ) (f : OnsetPrefix d N) (i : Fin (N+1)) : ℤ :=
  (f i).val - if i.val = 0 then 0 else
        ((f ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩).val : ℤ)

noncomputable def onsetPrefixNumerator (d N : ℕ) (f : OnsetPrefix d N) : ℤ[X] :=
  ∑ i : Fin (N+1), Polynomial.monomial i.val (onsetPrefixCoefficient d N f i)

/-- The numerators of all actual representations with onset at most N are
among the finite prefixes of counts bounded by the coordinate box. -/
theorem actual_onset_numerator_mem_prefix {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i,0 < w i) (A : Set ℕ) (N c : ℕ)
    (hc : ∀ n ≥ N, repCount w A n = c) :
    ∃ f : OnsetPrefix (Fintype.card ι) N,
      (f ⟨N,Nat.lt_succ_self _⟩).val = c ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
        (onsetPrefixNumerator (Fintype.card ι) N f : ℤ⟦X⟧) := by
  let d := Fintype.card ι
  let P := ∏ i, PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)
  have he (n : ℕ) : PowerSeries.coeff n P = (repCount w A n : ℤ) := by
    unfold P
    simp_rw [←weighted_series_as_expand A _ (hw _).ne']
    rw [←map_prod,PowerSeries.coeff_map,weighted_series_coeff_eq_repCount hw]
    rfl
  let f (i : Fin (N+1)) : Fin ((N+1)^d+1) := ⟨repCount w A i.val,by
    have H := repCount_le_box w hw A i.val
    exact Nat.lt_succ_of_le (H.trans
      (Nat.pow_le_pow_left (by have := i.isLt; omega) d))⟩
  refine ⟨f,hc N le_rfl,?_⟩
  rw [(numerator_eq_of_eventual_coeff P N (c:ℤ) (fun n hn => by rw [he,hc n hn])).1]
  congr 1
  unfold truncNumerator onsetPrefixNumerator
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => simp [f,onsetPrefixCoefficient,numerator_coeff_zero,he]
  | succ i => simp [f,onsetPrefixCoefficient,numerator_coeff_succ,he]

theorem actual_numerator_degree_iff {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i,0 < w i) (A : Set ℕ) (N c : ℕ) (Q : ℤ[X]) (hQ1 : Q.eval 1 = c)
    (hQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          (Q:ℤ⟦X⟧)) :
    Q.natDegree ≤ N ↔ ∀ n ≥ N, repCount w A n = c := by
  let P := ∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)
  have he (n : ℕ) : PowerSeries.coeff n P = (repCount w A n : ℤ) := by
    unfold P
    simp_rw [←weighted_series_as_expand A _ (hw _).ne']
    rw [←map_prod,PowerSeries.coeff_map,weighted_series_coeff_eq_repCount hw]
    rfl
  rw [numerator_degree_iff_onset P Q N hQ]
  simp only [he,hQ1,Int.natCast_inj]

#print axioms actual_onset_numerator_mem_prefix
#print axioms actual_numerator_degree_iff
end KiwiLean.P3a
