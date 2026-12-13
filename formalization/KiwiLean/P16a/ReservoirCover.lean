module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Covering a finite family by small reservoirs. In the independent
Bernoulli law, conditioning on inclusion of a prescribed set costs at
most its cardinality in the first moment. A greedy iteration of this
estimate covers the entire family. -/
@[expose] public section

namespace KiwiLean.P16a
open Finset Real
noncomputable section

namespace Reservoir
variable {V U : Finset ℕ} {p : ℕ → ℝ} {M k : ℕ} {q : ℝ}

/-- Weight of an outcome of independent selections from V. -/
private def mass (p : ℕ → ℝ) (V T : Finset ℕ) : ℝ :=
  (∏ z ∈ T, p z) * ∏ z ∈ V \ T, (1 - p z)

private lemma nonneg (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1) {T : Finset ℕ}
    (hT : T ∈ V.powerset) : 0 ≤ mass p V T :=
  mul_nonneg (prod_nonneg fun z hz => (hp z (mem_powerset.mp hT hz)).1)
    (prod_nonneg fun z hz => sub_nonneg.mpr (hp z (mem_sdiff.mp hz).1).2)

/-- Suppressing the exclusion weight on U computes the probability
that all of U is included. -/
private lemma include_mass (p : ℕ → ℝ) (hu : U ⊆ V) :
    ∑ T ∈ V.powerset with U ⊆ T, mass p V T = ∏ z ∈ U, p z := by
  let g (z : ℕ) := if z ∈ U then (0 : ℝ) else 1 - p z
  have he : (∏ z ∈ V, (p z + g z)) = ∏ z ∈ U, p z := by
    rw [← inter_eq_right.mpr hu, ← prod_ite_mem]
    refine prod_congr rfl fun z _ => ?_
    by_cases hz : z ∈ U <;> simp [g,hz]
  rw [← he, prod_add, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : U ⊆ T
  · rw [ite_eq_left ht]
    exact congrArg ((∏ z ∈ T, p z) * ·) (prod_congr rfl fun z hz =>
      (ite_eq_right (show z ∉ U from fun h => (mem_sdiff.mp hz).2 (ht h))).symm)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp ht
  have hzero : (∏ i ∈ V \ T, g i) = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨hu hz,hz'⟩) (by simp [g,hz])
  rw [ite_eq_right ht,hzero,mul_zero]

private lemma total (p : ℕ → ℝ) (V : Finset ℕ) : ∑ T ∈ V.powerset, mass p V T = 1 := by
  simpa using include_mass p (empty_subset V)

private lemma first_moment (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : U ⊆ V) (hs : U.card ≤ M) :
    ∑ T ∈ V.powerset with U ⊆ T, (T.card : ℝ) * mass p V T ≤
      2 * M * ∏ z ∈ U, p z := by
  let A := V.powerset.filter (fun T => U ⊆ T)
  have he (T : Finset ℕ) (hT : T ∈ A) :
      (T.card : ℝ) * mass p V T = ∑ z ∈ V, if z ∈ T then mass p V T else 0 := by
    have ht := mem_powerset.mp (mem_filter.mp hT).1
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ht, sum_const, nsmul_eq_mul]
  have hbound (z : ℕ) (hz : z ∈ V) :
      (∑ T ∈ A, if z ∈ T then mass p V T else 0) ≤
        ((if z ∈ U then 1 else 0) + p z) * ∏ i ∈ U, p i := by
    have hset : A.filter (fun T => z ∈ T) = V.powerset.filter (fun T => insert z U ⊆ T) := by
      ext T
      simp only [A,mem_filter,insert_subset_iff]
      tauto
    rw [← sum_filter,hset,include_mass p (insert_subset hz hu)]
    by_cases h : z ∈ U
    · rw [insert_eq_of_mem h,ite_eq_left h,add_mul,one_mul]
      exact le_add_of_nonneg_right
        (mul_nonneg (hp z hz).1 (prod_nonneg fun i hi => (hp i (hu hi)).1))
    · rw [prod_insert h,ite_eq_right h,zero_add]
  rw [sum_congr rfl he, sum_comm]
  refine (sum_le_sum hbound).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hu]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm,Nat.cast_le (α := ℝ) |>.mpr hs])
    (prod_nonneg fun i hi => (hp i (hu hi)).1)

/-- Conditional Markov bound in unnormalized form. The integral threshold
4M+1 also handles M = 0. -/
private lemma small_mass (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : U ⊆ V) (hs : U.card ≤ M) :
    (∏ z ∈ U, p z) / 2 ≤
      ∑ T ∈ V.powerset.filter (fun T => T.card ≤ 4*M) with U ⊆ T, mass p V T := by
  let A := V.powerset.filter (fun T => U ⊆ T)
  let B := A.filter (fun T => ¬ T.card ≤ 4*M)
  have tail : (4*(M:ℝ)+1) * (∑ T ∈ B, mass p V T) ≤ 2*M * ∏ z ∈ U, p z := by
    rw [mul_sum]
    refine le_trans (b := ∑ T ∈ B, (T.card : ℝ) * mass p V T) ?_
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ A) ?_).trans (first_moment hp hm hu hs))
    · refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_
        (nonneg hp (mem_filter.mp (mem_filter.mp hT).1).1)
      have ht := (mem_filter.mp hT).2
      exact_mod_cast (show 4*M + 1 ≤ T.card by omega)
    · exact fun T hT _ => mul_nonneg (Nat.cast_nonneg _) (nonneg hp (mem_filter.mp hT).1)
  have hpos : 0 ≤ ∏ z ∈ U, p z := prod_nonneg fun z hz => (hp z (hu hz)).1
  have ht : ∑ T ∈ B, mass p V T ≤ (∏ z ∈ U, p z) / 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*(M:ℝ)+1 by positivity)).mp
    linarith only [tail,hpos]
  have hsum : (∑ T ∈ A with T.card ≤ 4*M, mass p V T) + ∑ T ∈ B, mass p V T =
      ∏ z ∈ U, p z :=
    (sum_filter_add_sum_filter_not A (fun T => T.card ≤ 4*M) _).trans (include_mass p hu)
  have he : (V.powerset.filter (fun T => T.card ≤ 4*M)).filter (fun T => U ⊆ T) =
      A.filter (fun T => T.card ≤ 4*M) := by
    ext T
    simp only [A,mem_filter]
    tauto
  rw [he]
  linarith only [ht,hsum]

variable {ι : Type*} {E : Finset ι} {P : ι → Finset ℕ}

/-- A single small set covers a q/2 fraction of the family. -/
private lemma step (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : ∀ i ∈ E, P i ⊆ V)
    (hs : ∀ i ∈ E, (P i).card ≤ M) (hl : ∀ i ∈ E, q ≤ ∏ z ∈ P i, p z) :
    ∃ T : Finset ℕ, T.card ≤ 4*M ∧
      ((E.filter fun i => ¬ P i ⊆ T).card : ℝ) ≤ E.card * exp (-(q/2)) := by
  let A := V.powerset.filter fun T => T.card ≤ 4*M
  let hits (T : Finset ℕ) := (E.filter fun i => P i ⊆ T).card
  have hA : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨T,hT,hmax⟩ := A.exists_max_image hits hA
  have hmass : ∑ S ∈ A, mass p V S ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ V.powerset) fun _ h _ =>
      nonneg hp h).trans_eq (total p V)
  have hmany : E.card * (q/2) ≤ (hits T : ℝ) := by
    calc
      _ = ∑ _ ∈ E, q/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ E, ∑ S ∈ A with P i ⊆ S, mass p V S :=
        sum_le_sum fun i hi => (div_le_div_of_nonneg_right (hl i hi) (by norm_num : (0:ℝ) ≤ 2)).trans
          (small_mass hp hm (hu i hi) (hs i hi))
      _ = ∑ S ∈ A, (hits S : ℝ) * mass p V S := by
        simp_rw [sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun S _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ ∑ S ∈ A, (hits T : ℝ) * mass p V S :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax _ hS))
          (nonneg hp (mem_filter.mp hS).1)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hmass
  refine ⟨T,(mem_filter.mp hT).2,?_⟩
  have he : (hits T : ℝ) + (E.filter fun i => ¬ P i ⊆ T).card = E.card := by
    unfold hits
    exact_mod_cast card_filter_add_card_filter_not (s := E) (fun i => P i ⊆ T)
  linarith only [he,hmany,mul_le_mul_of_nonneg_left (add_one_le_exp (-(q/2)))
    (Nat.cast_nonneg (α := ℝ) E.card)]

private lemma iterate (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : ∀ i ∈ E, P i ⊆ V)
    (hs : ∀ i ∈ E, (P i).card ≤ M) (hl : ∀ i ∈ E, q ≤ ∏ z ∈ P i, p z)
    (hk : (E.card : ℝ) < exp (k*q/2)) :
    ∃ T : Fin k → Finset ℕ, (∀ j, (T j).card ≤ 4*M) ∧ ∀ i ∈ E, ∃ j, P i ⊆ T j := by
  induction k generalizing E with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_div,exp_zero] at hk
    have hz : E = ∅ := card_eq_zero.mp (Nat.cast_lt_one.mp hk)
    exact ⟨fun _ => ∅,fun _ => by simp,by simp [hz]⟩
  | succ k ih =>
    obtain ⟨S,hS,hrem⟩ := step hp hm hu hs hl
    let F := E.filter fun i => ¬ P i ⊆ S
    have hk' : (F.card : ℝ) < exp (k*q/2) := by
      have hh := hrem.trans_lt (mul_lt_mul_of_pos_right hk (exp_pos _))
      rw [← exp_add,Nat.cast_succ,show ((k:ℝ)+1)*q/2 + -(q/2) = k*q/2 by ring] at hh
      exact hh
    have hsub : F ⊆ E := filter_subset _ _
    obtain ⟨T,ht,hcov⟩ := ih (fun i hi => hu i (hsub hi)) (fun i hi => hs i (hsub hi))
      (fun i hi => hl i (hsub hi)) hk'
    refine ⟨Fin.cons S T,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hS
      · simpa using ht l
    · intro i hi
      by_cases h : P i ⊆ S
      · exact ⟨0,by simpa using h⟩
      obtain ⟨l,hl⟩ := hcov i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨l.succ,by simpa using hl⟩

end Reservoir

/-- Cover a finite family by k reservoirs of size at most 4M each. Each
member of the family must have inclusion probability at least q under
independent selections of total expected size at most M. -/
theorem reservoir_cover {ι : Type*} {V : Finset ℕ} {p : ℕ → ℝ} {M k : ℕ} {q : ℝ}
    {E : Finset ι} {P : ι → Finset ℕ} (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : ∀ i ∈ E, P i ⊆ V)
    (hs : ∀ i ∈ E, (P i).card ≤ M) (hq : 0 < q) (hl : ∀ i ∈ E, q ≤ ∏ z ∈ P i, p z)
    (hk : 2*(log (E.card+1)+1) ≤ k*q) :
    ∃ (c : ι → Fin k) (T : Fin k → Finset ℕ), (∀ j, (T j).card ≤ 4*M) ∧
      ∀ i ∈ E, P i ⊆ T (c i) := by
  classical
  have hlog : 0 ≤ log ((E.card:ℝ)+1) := log_nonneg (by simp)
  have hkpos : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    (show 0 < k*q by linarith only [hk,hlog]) hq.le)
  have hbound : (E.card : ℝ) < exp (k*q/2) :=
    (lt_add_one _).trans ((log_lt_iff_lt_exp (by positivity)).mp (by linarith only [hk]))
  obtain ⟨T,hT,hcov⟩ := Reservoir.iterate hp hm hu hs hl hbound
  let c (i : ι) : Fin k := if hi : i ∈ E then (hcov i hi).choose else ⟨0,hkpos⟩
  exact ⟨c,T,hT,fun i hi => by rw [show c i = _ from dite_eq_left hi]; exact (hcov i hi).choose_spec⟩

end
end KiwiLean.P16a
