import KiwiLean.R411.CollarVariation
import Mathlib.Algebra.Polynomial.Taylor

/-! # Factoring the initial polynomial into the comparison cone

Removing the zeros left of the junction leaves a full alternating
Taylor jet. Each Taylor monomial appends copies of the junction to
the initial list of roots.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Polynomial Finset

variable {b s : ℝ} {m n q : ℕ} {p : ℝ[X]} {z : ℕ → ℝ} {v : ℕ → ℝ}

theorem CoeffSigns.full (h : CoeffSigns v n s n) (i : ℕ) (hi : i < n) :
    0 < s*(-1)^i*v i := by
  obtain ⟨j,hj,ho,hs⟩ := h
  have hl (k : ℕ) (hk : k < n) : k ≤ j k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (ho k hk))
  have hu (k : ℕ) (hk : i ≤ k) (hk' : k < n) : j i + (k-i) ≤ j k := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k h ih => have := ho k hk'; have := ih (by omega); omega
  have ha := hu (n-1) (by omega) (by omega)
  have he : j i = i := by have := hj (n-1) (by omega); have := hl i hi; omega
  simpa only [he] using hs i hi

theorem Cone.sum {ι : Type*} (A : Finset ι) (P : ι → ℝ[X])
    (h : ∀ i ∈ A, Cone n b (P i)) : Cone n b (∑ i ∈ A, P i) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [sum_empty]; exact Cone.zero
  | @insert i A hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Cone.append (hz : Capped n b m z) (hi : m+q ≤ n) :
    Cone n b (((-1:ℝ)^(m+q)) • (term m z * (X-C b)^q)) := by
  let u (i : ℕ) := if i < m then z i else b
  have hc : Capped n b (m+q) u := by
    refine ⟨hi,fun i _ => ?_⟩
    unfold u
    split
    · exact hz.2 i ‹_›
    · exact min_le_left _ _
  have he : term (m+q) u = term m z * (X-C b)^q := by
    rw [term,prod_range_add]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [show u i = z i from ite_eq_left (mem_range.mp hi)]
    · simp [u]
  rw [←he]
  exact Cone.basis hc

theorem jet_coeff (p : ℝ[X]) (b : ℝ) (i : ℕ) :
    jets p b i = (i.factorial:ℝ)*(taylor b p).coeff i := by
  rw [jets,←factorial_smul_hasseDeriv,taylor_coeff,LinearMap.smul_apply,eval_smul,nsmul_eq_mul]

theorem Cone.taylor_mul (hz : Capped n b m z) (hd : p.natDegree < n-m)
    (hs : CoeffSigns (jets p b) (n-m) ((-1:ℝ)^m) (n-m)) :
    Cone n b (term m z * p) := by
  conv => arg 3; rhs; rw [←sum_taylor_eq p b]
  rw [Polynomial.sum_def,Finset.mul_sum]
  apply Cone.sum
  intro i hi
  have hu := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  rw [natDegree_taylor] at hu
  have hc := hs.full i (hu.trans_lt hd)
  rw [jet_coeff,←pow_add] at hc
  have hp : 0 ≤ (-1:ℝ)^(m+i)*(taylor b p).coeff i := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (i.factorial:ℝ))
    linarith only [hc]
  have hh := Cone.smul hp (Cone.append hz (show m+i ≤ n by omega))
  rw [smul_smul,mul_right_comm,←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow,
    one_mul,smul_eq_C_mul] at hh
  convert hh using 1
  ring

theorem factor_run (z : ℕ → ℝ) (hm : m < n) (hp : p ≠ 0) (hd : p.natDegree < n)
    (ho : ∀ i < m, ∀ j < m, i < j → z i < z j)
    (hb : ∀ i < m, z i ≤ b) (hz : ∀ i < m, p.eval (z i) = 0)
    (hs : CoeffSigns (jets p b) n s q) :
    ∃ r : ℝ[X], p = term m z * r ∧ r.natDegree < n-m ∧
      CoeffSigns (jets r b) (n-m) s q := by
  induction m with
  | zero => exact ⟨p,by simp [term],hd,hs⟩
  | succ m ih =>
    obtain ⟨r,he,hr,ht⟩ := ih (by omega)
      (fun i hi j hj => ho i (by omega) j (by omega))
      (fun i hi => hb i (by omega)) (fun i hi => hz i (by omega))
    have hr' : r.eval (z m) = 0 := by
      have hh := hz m (by omega)
      rw [he,eval_mul] at hh
      refine (mul_eq_zero.mp hh).resolve_left ?_
      rw [term,eval_prod]
      apply prod_ne_zero_iff.mpr
      intro i hi
      rw [eval_sub,eval_X,eval_C]
      exact (sub_pos.mpr (ho i (by have := mem_range.mp hi; omega) m (by omega)
        (mem_range.mp hi))).ne'
    obtain ⟨r',he'⟩ := dvd_iff_isRoot.mpr (show r.IsRoot (z m) from hr')
    have hn : r' ≠ 0 := by intro hh; simp [he,he',hh] at hp
    rw [he',natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hr
    have hu : r'.natDegree < n-(m+1) := by omega
    rw [he',show n-m = n-(m+1)+1 by omega] at ht
    refine ⟨r',?_,hu,ht.divide hu (hb m (by omega))⟩
    rw [he,he',term,term,prod_range_succ,mul_assoc]

theorem Cone.of_roots (hc : Capped n b m z) (hm : m < n) (hp : p ≠ 0) (hd : p.natDegree < n)
    (ho : ∀ i < m, ∀ j < m, i < j → z i < z j)
    (hb : ∀ i < m, z i ≤ b) (hz : ∀ i < m, p.eval (z i) = 0)
    (hs : CoeffSigns (jets p b) n ((-1:ℝ)^m) (n-m)) : Cone n b p := by
  obtain ⟨r,he,hr,ht⟩ := factor_run z hm hp hd ho hb hz hs
  rw [he]
  exact Cone.taylor_mul hc hr ht

#print axioms Cone.of_roots
end KiwiLean.R411.Collar
