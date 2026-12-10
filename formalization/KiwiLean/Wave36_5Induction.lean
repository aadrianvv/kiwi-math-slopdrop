import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct induction route for the permutohedron. With the specific weights
i(n-i), deleting the final position leaves strictly larger rates than the
same formula at size n-1. Thus the complement of the one-label subspace
can use a stronger energy inequality without a general interchange theorem. -/
namespace KiwiLean.Wave36_5Induction
open Finset

def edgeWeight (n i : ℕ) : ℝ := (i:ℝ)*((n:ℝ)-i)

/-- The retained edge rates dominate the preceding weighted path by a
common strict factor. This is the induction margin for conditional classes. -/
theorem weighted_truncation (n i : ℕ) (hn : 0 < n) :
    (1+1/(n:ℝ))*edgeWeight n i ≤ edgeWeight (n+1) i := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold edgeWeight
  push_cast
  apply le_of_mul_le_mul_right _ hnR
  have e : ((1+1/(n:ℝ))*((i:ℝ)*(n-i)))*n = ((n:ℝ)+1)*i*(n-i) := by
    field_simp
  rw [e]
  nlinarith [sq_nonneg (i:ℝ)]

theorem weighted_energy_boost (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (1+1/(n:ℝ))*(∑ i, edgeWeight n i.val*a i) ≤
      ∑ i, edgeWeight (n+1) i.val*a i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_truncation n i.val hn) (ha i)

/-- The algebraic closure step when the one-label component has constant 2
and its orthogonal complement has the strictly stronger inductive bound. -/
theorem split_energy_gap (e u v eU eV ε : ℝ)
    (hε : 0 < ε) (hv : 0 ≤ v) (he : e=eU+eV)
    (hu : 2*u≤eU) (hV : (2+ε)*v≤eV) :
    2*(u+v)≤e ∧ (e=2*(u+v) → v=0) := by
  have h := mul_nonneg hε.le hv
  constructor
  · linarith
  · intro hs
    by_contra! hne
    have hh := mul_pos hε (lt_of_le_of_ne hv (Ne.symm hne))
    linarith

#print axioms weighted_energy_boost
#print axioms split_energy_gap

section Slices
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def slicePerm (a : Option V) (p : Equiv.Perm V) : Equiv.Perm (Option V) :=
  Equiv.Perm.decomposeOption.symm (a,p)

omit [Fintype V] in
theorem slicePerm_apply_none (a : Option V) (p : Equiv.Perm V) :
    slicePerm a p none = a := by
  simp [slicePerm,Equiv.Perm.decomposeOption]

omit [Fintype V] in
theorem slicePerm_mul (a : Option V) (p s : Equiv.Perm V) :
    slicePerm a (p*s) = slicePerm a p * s.optionCongr := by
  ext i
  cases i <;> simp [slicePerm,Equiv.Perm.decomposeOption,Equiv.Perm.mul_apply]

variable (s : I → Equiv.Perm V) (w : I → ℝ)

def energySmall (f : Equiv.Perm V → ℝ) : ℝ :=
  ∑ p, ∑ i, w i * (f (p*s i)-f p)^2

def energyOmitLast (f : Equiv.Perm (Option V) → ℝ) : ℝ :=
  ∑ p, ∑ i, w i * (f (p*(s i).optionCongr)-f p)^2

theorem sum_over_slices (g : Equiv.Perm (Option V) → ℝ) :
    (∑ p, g p) = ∑ a, ∑ q, g (slicePerm a q) := by
  exact (Equiv.sum_comp Equiv.Perm.decomposeOption.symm g).symm.trans
    (Fintype.sum_prod_type (fun x : Option V × Equiv.Perm V => g (slicePerm x.1 x.2)))

/-- An inequality on the smaller permutation space lifts to the part of the
larger space whose sums vanish in each slice with fixed last label. -/
theorem conditional_energy_gap (gap : ℝ)
    (ih : ∀ f : Equiv.Perm V → ℝ, (∑ p, f p)=0 →
      gap*(∑ p, (f p)^2) ≤ energySmall s w f)
    (v : Equiv.Perm (Option V) → ℝ)
    (hv : ∀ a, (∑ p, v (slicePerm a p))=0) :
    gap*(∑ p, (v p)^2) ≤ energyOmitLast s w v := by
  unfold energyOmitLast
  rw [sum_over_slices (fun p => (v p)^2),
      sum_over_slices (fun p => ∑ i, w i * (v (p*(s i).optionCongr)-v p)^2), mul_sum]
  apply sum_le_sum
  intro a _
  have H := ih (fun p => v (slicePerm a p)) (hv a)
  unfold energySmall at H
  simpa only [slicePerm_mul] using H

#print axioms conditional_energy_gap
end Slices


/-- The interval inequality from summing path slopes and Cauchy–Schwarz. -/
theorem interval_path_energy (f : ℕ → ℝ) (i j : ℕ) (h : i ≤ j) :
    (f j-f i)^2 ≤ ((j:ℝ)-i) * ∑ r ∈ Ico i j, (f (r+1)-f r)^2 := by
  have H := sq_sum_le_card_mul_sum_sq (s:=Ico i j) (f:=fun r => f (r+1)-f r)
  rw [sum_Ico_sub f h,Nat.card_Ico,Nat.cast_sub h] at H
  exact H

theorem range_cast_sum (m : ℕ) :
    (∑ i ∈ range m, (i:ℝ)) = (m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- Count the interval coefficient of a path slope. The factor n/2 is
exact and leaves the permutohedron's weight t(n-t). -/
theorem interval_lengths_crossing (n t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range t, ∑ j ∈ Ico t n, ((j:ℝ)-i)) =
      (n:ℝ)/2*edgeWeight n t := by
  have h := range_cast_sum n
  have ht' := range_cast_sum t
  rw [show (∑ i ∈ range t, ∑ j ∈ Ico t n, ((j:ℝ)-i)) =
      (t:ℝ)*(∑ j ∈ Ico t n,(j:ℝ)) - ((n:ℝ)-t)*(∑ i ∈ range t,(i:ℝ)) by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.card_Ico,
      Nat.cast_sub ht,← mul_sum]]
  rw [sum_Ico_eq_sub (fun j => (j:ℝ)) ht,h,ht']
  unfold edgeWeight
  ring

#print axioms interval_path_energy
#print axioms interval_lengths_crossing

theorem truncated_interchange_gap {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (s : I → Equiv.Perm V) (w w' : I → ℝ) (base ε : ℝ)
    (rates : ∀ i, (1+ε)*w i ≤ w' i) (hε : 0 ≤ ε)
    (ih : ∀ f : Equiv.Perm V → ℝ, (∑ p, f p)=0 →
      base*(∑ p, (f p)^2) ≤ energySmall s w f)
    (v : Equiv.Perm (Option V) → ℝ)
    (hv : ∀ a, (∑ p, v (slicePerm a p))=0) :
    ((1+ε)*base)*(∑ p, (v p)^2) ≤ energyOmitLast s w' v := by
  have H := conditional_energy_gap s w base ih v hv
  calc
    _ = (1+ε)*(base*(∑ p, (v p)^2)) := by ring
    _ ≤ (1+ε)*energyOmitLast s w v := mul_le_mul_of_nonneg_left H (by linarith)
    _ ≤ _ := by
      unfold energyOmitLast
      simp only [mul_sum, ← mul_assoc]
      apply sum_le_sum
      intro p _
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (rates i) (sq_nonneg _)

#print axioms truncated_interchange_gap

/-- Summing the interval Cauchy–Schwarz bounds counts each path edge
with exactly its weighted coefficient. -/
theorem sum_interval_bounds (n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n,
      ((j:ℝ)-i) * ∑ r ∈ Ico i j, u r) =
    (n:ℝ)/2 * (∑ r ∈ range n, edgeWeight n (r+1)*u r) := by
  let F (i j r : ℕ) : ℝ := if i ≤ r ∧ r < j then ((j:ℝ)-i)*u r else 0
  have E : (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, ((j:ℝ)-i) * ∑ r ∈ Ico i j, u r) =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ r ∈ range n, F i j r := by
    apply sum_congr rfl
    intro i hi
    have e : Ico (i+1) n = (range n).filter (i < ·) := by ext j; simp [and_comm]
    rw [e,sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : i < j
    · rw [ite_eq_left h,mul_sum]
      have e' : Ico i j = (range n).filter (fun r => i ≤ r ∧ r < j) := by
        ext r
        simp only [mem_Ico,mem_filter,mem_range]
        constructor
        · intro hr
          exact ⟨hr.2.trans (mem_range.mp hj),hr⟩
        · exact And.right
      rw [e',sum_filter]
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro r _
      have hh : ¬ (i ≤ r ∧ r < j) := fun H => h (lt_of_le_of_lt H.1 H.2)
      simp [F,hh]
  rw [E]
  have C : (∑ i ∈ range n, ∑ j ∈ range n, ∑ r ∈ range n, F i j r) =
    ∑ r ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n, F i j r := by
    calc
      _ = ∑ i ∈ range n, ∑ r ∈ range n, ∑ j ∈ range n, F i j r := by
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  rw [C,mul_sum]
  apply sum_congr rfl
  intro r hr
  have h : r+1 ≤ n := mem_range.mp hr
  have e : (∑ i ∈ range n, ∑ j ∈ range n, F i j r) =
      (∑ i ∈ range (r+1), ∑ j ∈ Ico (r+1) n, ((j:ℝ)-i))*u r := by
    rw [sum_mul]
    have X : range (r+1) = (range n).filter (fun i => i ≤ r) := by
      ext i
      simp only [mem_range,mem_filter,Nat.lt_succ_iff]
      exact ⟨fun he => ⟨lt_of_le_of_lt he (mem_range.mp hr),he⟩,And.right⟩
    rw [X,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ r
    · rw [ite_eq_left hi, sum_mul]
      have Y : Ico (r+1) n = (range n).filter (r < ·) := by
        ext j; simp [and_comm]
      rw [Y,sum_filter]
      apply sum_congr rfl
      intro j _
      simp [F,hi]
    · simp [F,hi]
  rw [e,interval_lengths_crossing n (r+1) h]
  ring

#print axioms sum_interval_bounds

theorem unordered_path_variance (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, (f j-f i)^2) =
      (n:ℝ)*(∑ i ∈ range n, (f i)^2) - (∑ i ∈ range n, f i)^2 := by
  let A (i j : ℕ) : ℝ := if i<j then (f j-f i)^2 else 0
  have E : (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, (f j-f i)^2) =
      ∑ i ∈ range n, ∑ j ∈ range n, A i j := by
    apply sum_congr rfl
    intro i _
    have e : Ico (i+1) n = (range n).filter (i < ·) := by
      ext j; simp [and_comm]
    rw [e,sum_filter]
  have T : (∑ i ∈ range n, ∑ j ∈ range n, A i j) +
      (∑ i ∈ range n, ∑ j ∈ range n, A j i) =
      ∑ i ∈ range n, ∑ j ∈ range n, (f j-f i)^2 := by
    simp_rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [A,hij,not_lt_of_ge hij.le]
    · simp [A]
    · simp [A,hij,not_lt_of_ge hij.le]
      ring
  have S : (∑ i ∈ range n, ∑ j ∈ range n, (f j-f i)^2) =
      2*((n:ℝ)*(∑ i ∈ range n, (f i)^2) - (∑ i ∈ range n, f i)^2) := by
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range n, ((f i)^2 + (f j)^2 - 2*f i*f j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← sum_mul,
          sum_const,card_range,nsmul_eq_mul]
        ring
  rw [E]
  rw [sum_comm (f:=fun i j => A j i),S] at T
  linarith

/-- Scalar Poincaré inequality with sharp constant 2 and no spectral theory:
sum exact length-counted interval Cauchy–Schwarz bounds. -/
theorem one_label_poincare (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (hf : (∑ i ∈ range n, f i)=0) :
    2*(∑ i ∈ range n, (f i)^2) ≤ ∑ r ∈ range n,
      edgeWeight n (r+1)*(f (r+1)-f r)^2 := by
  have H :
      (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, (f j-f i)^2) ≤
        ∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, ((j:ℝ)-i) *
          ∑ r ∈ Ico i j, (f (r+1)-f r)^2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j hj
    exact interval_path_energy f i j ((mem_Ico.mp hj).1.trans' (Nat.le_succ i))
  rw [unordered_path_variance,hf,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
      sum_interval_bounds] at H
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  linarith

#print axioms one_label_poincare

section Orthogonality
variable {V : Type*} [Fintype V] [DecidableEq V]

def assignment (A : V → V → ℝ) (p : Equiv.Perm V) : ℝ :=
  ∑ i, A i (p i)

def IsComplement (v : Equiv.Perm V → ℝ) : Prop :=
  ∀ A : V → V → ℝ, (∑ p, v p * assignment A p) = 0

omit [DecidableEq V] in
theorem assignment_mul (A : V → V → ℝ) (p s : Equiv.Perm V) :
    assignment A (p*s) = assignment (fun i a => A (s.symm i) a) p := by
  unfold assignment
  have E := Equiv.sum_comp s (fun i => A (s.symm i) (p i))
  simpa only [s.symm_apply_apply,Equiv.Perm.mul_apply] using E

theorem orthogonal_edge_difference (A : V → V → ℝ) (v : Equiv.Perm V → ℝ)
    (hv : IsComplement v) (s : Equiv.Perm V) :
    (∑ p, (v (p*s)-v p)*(assignment A (p*s)-assignment A p)) = 0 := by
  let R : Equiv.Perm V ≃ Equiv.Perm V := Equiv.mulRight s
  have h := hv A
  have h₁ : (∑ p, v (p*s)*assignment A (p*s)) = 0 :=
    (Equiv.sum_comp R (fun p => v p * assignment A p)).trans h
  have h₂ : (∑ p, v p*assignment A (p*s)) = 0 := by
    simp_rw [assignment_mul]
    exact hv _
  have h₃ : (∑ p, v (p*s)*assignment A p) = 0 := by
    have H := Equiv.sum_comp R (fun p => v p * assignment A (p*s⁻¹))
    change (∑ p, v (p*s)*assignment A ((p*s)*s⁻¹)) = _ at H
    simp only [mul_inv_cancel_right] at H
    rw [H]
    simp_rw [assignment_mul]
    exact hv _
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,h,h₁,h₂,h₃]
  ring

theorem complement_slice_mean (v : Equiv.Perm (Option V) → ℝ)
    (hv : IsComplement v) (a : Option V) :
    (∑ p, v (slicePerm a p))=0 := by
  let B (i j : Option V) : ℝ := if i=none ∧ j=a then 1 else 0
  have e (p : Equiv.Perm (Option V)) : assignment B p = if p none=a then 1 else 0 := by
    unfold assignment
    rw [Fintype.sum_option]
    simp [B]
  have H := hv B
  simp_rw [e, mul_ite, mul_one, mul_zero] at H
  rw [sum_over_slices (fun p => if p none = a then v p else 0)] at H
  simp only [slicePerm_apply_none, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at H
  exact H

#print axioms orthogonal_edge_difference
#print axioms complement_slice_mean
end Orthogonality

section Projection
variable {V : Type*} [Fintype V] [DecidableEq V]

def assignmentLinear :
    (V → V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Equiv.Perm V) where
  toFun A := WithLp.toLp 2 (assignment A)
  map_add' A B := by ext p; exact sum_add_distrib
  map_smul' c A := by ext p; exact (mul_sum _ _ _).symm

/-- Decompose every scalar function into assignment functions and the
complement whose conditional means vanish in all one-label slices. -/
theorem exists_assignment_complement (f : Equiv.Perm V → ℝ) :
    ∃ (A : V → V → ℝ) (v : Equiv.Perm V → ℝ),
      (∀ p, f p = assignment A p + v p) ∧ IsComplement v := by
  let L : (V → V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Equiv.Perm V) := assignmentLinear
  let K := LinearMap.range L
  let u := K.orthogonalProjectionOnto (WithLp.toLp 2 f)
  obtain ⟨A,hA⟩ := u.property
  let v (p : Equiv.Perm V) := f p - assignment A p
  refine ⟨A,v,fun p => by simp [v],?_⟩
  intro B
  have H := K.starProjection_inner_eq_zero (WithLp.toLp 2 f) (L B) ⟨B,rfl⟩
  change inner ℝ (WithLp.toLp 2 f - (u : EuclideanSpace ℝ (Equiv.Perm V))) (L B) = 0 at H
  rw [← hA] at H
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at H
  simpa [L,assignmentLinear,v,mul_comm] using H

#print axioms exists_assignment_complement
end Projection

section EnergySplit
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem assignment_energy_split (s : I → Equiv.Perm V) (w : I → ℝ)
    (A : V → V → ℝ) (v : Equiv.Perm V → ℝ) (hv : IsComplement v) :
    energySmall s w (fun p => assignment A p + v p) =
      energySmall s w (assignment A) + energySmall s w v := by
  unfold energySmall
  rw [sum_comm (f:=fun p i => w i * ((assignment A (p*s i)+v (p*s i)) -
      (assignment A p+v p))^2),
    sum_comm (f:=fun p i => w i * (assignment A (p*s i)-assignment A p)^2),
    sum_comm (f:=fun p i => w i * (v (p*s i)-v p)^2), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_sum]
  rw [← mul_add]
  congr 1
  have E : (∑ p, (assignment A (p*s i)+v (p*s i)-(assignment A p+v p))^2) =
      ∑ p, ((assignment A (p*s i)-assignment A p)^2 + (v (p*s i)-v p)^2 +
        2*((v (p*s i)-v p)*(assignment A (p*s i)-assignment A p))) := by
    apply sum_congr rfl
    intro p _
    ring
  rw [E]
  simp only [sum_add_distrib,← mul_sum,orthogonal_edge_difference A v hv, mul_zero,add_zero]

theorem assignment_variance_split (A : V → V → ℝ) (v : Equiv.Perm V → ℝ)
    (hv : IsComplement v) :
    (∑ p, (assignment A p+v p)^2) =
      (∑ p, (assignment A p)^2) + (∑ p, (v p)^2) := by
  calc
    _ = ∑ p, ((assignment A p)^2 + (v p)^2 + 2*(v p * assignment A p)) := by
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by simp only [sum_add_distrib,← mul_sum,hv A,mul_zero,add_zero]

#print axioms assignment_energy_split
#print axioms assignment_variance_split
end EnergySplit

section Uniform
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Any injective prescription on two positions extends to a permutation. -/
theorem exists_perm_pair {i j a b : V} (h : i ≠ j) (hab : a ≠ b) :
    ∃ p : Equiv.Perm V, p i = a ∧ p j = b := by
  let t := Equiv.swap i a
  let c := t j
  have e : t i = a := Equiv.swap_apply_left i a
  have hc : c ≠ a := by
    intro he
    exact h (t.injective (e.trans he.symm))
  let s := Equiv.swap c b
  refine ⟨s*t, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply,e]
    exact Equiv.swap_apply_of_ne_of_ne hc.symm hab
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left c b

def pairFiber (i j a b : V) : Finset (Equiv.Perm V) :=
  univ.filter (fun p => p i = a ∧ p j = b)

theorem card_pair_fiber {i j a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    (pairFiber i j a b).card = (pairFiber i j c d).card := by
  obtain ⟨s,hs,hs'⟩ := exists_perm_pair hab hcd
  have E : pairFiber i j c d = (pairFiber i j a b).map (Equiv.mulLeft s).toEmbedding := by
    ext p
    simp only [pairFiber,mem_filter,mem_univ,true_and,mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro ⟨hp,hp'⟩
      refine ⟨s⁻¹*p,⟨?_,?_⟩,?_⟩
      · change s.symm (p i) = a
        rw [hp,← hs,s.symm_apply_apply]
      · change s.symm (p j) = b
        rw [hp',← hs',s.symm_apply_apply]
      · change s*(s⁻¹*p)=p
        simp
    · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
      change s (q i) = c ∧ s (q j) = d
      rw [hq,hq',hs,hs']
      exact ⟨rfl,rfl⟩
  rw [E,card_map]

/-- The diagonal-free two-position distribution, with the common fiber size
left as a natural number instead of dividing by the order of the group. -/
theorem sum_two_entries {i j : V} (hij : i ≠ j) (g : V × V → ℝ) :
    (∑ p : Equiv.Perm V, g (p i,p j)) =
      ((pairFiber i j i j).card:ℝ) *
        ∑ q ∈ (univ : Finset (V × V)).filter (fun q => q.1 ≠ q.2), g q := by
  let T := (univ : Finset (V × V)).filter (fun q => q.1 ≠ q.2)
  let F (p : Equiv.Perm V) : V × V := (p i,p j)
  have fmaps : ∀ p : Equiv.Perm V, p ∈ (univ : Finset (Equiv.Perm V)) → F p ∈ T := by
    intro p _
    simpa [F,T] using p.injective.ne hij
  change (∑ p, (g ∘ F) p) = ((pairFiber i j i j).card:ℝ) * ∑ q ∈ T, g q
  rw [← sum_fiberwise_of_maps_to fmaps (g ∘ F),mul_sum]
  apply sum_congr rfl
  intro q hq
  have hne : q.1 ≠ q.2 := by simpa [T] using hq
  have E : (univ.filter (fun p => F p = q)) = pairFiber i j q.1 q.2 := by
    ext p
    simp [F,pairFiber,Prod.ext_iff]
  calc
    _ = ∑ _ ∈ pairFiber i j q.1 q.2, g q := by
      apply sum_congr E
      intro p hp
      have hh := (mem_filter.mp hp).2
      exact congrArg g (Prod.ext hh.1 hh.2)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_pair_fiber hne hij]

#print axioms sum_two_entries
end Uniform

section UniformMoments
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_pairs_erase (g : V × V → ℝ) :
    (∑ q ∈ (univ : Finset (V × V)).filter (fun q => q.1 ≠ q.2), g q) =
      ∑ a : V, ∑ b ∈ univ.erase a, g (a,b) := by
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ b ∈ (univ : Finset V), if b ≠ a then g (a,b) else 0 := by
      apply sum_congr rfl
      intro b _
      simp [ne_comm]
    _ = _ := by
      rw [← sum_filter]
      apply sum_congr (by ext b; simp) (fun _ _ => rfl)

noncomputable def pairScale (V : Type*) [Fintype V] [DecidableEq V] : ℝ :=
  (Fintype.card (Equiv.Perm V):ℝ) /
    ((Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1))

theorem card_eq_pairScale {i j : V} (hij : i ≠ j) :
    ((pairFiber i j i j).card:ℝ) = pairScale V := by
  have E := sum_two_entries hij (fun _ => (1:ℝ))
  rw [sum_pairs_erase] at E
  have nc : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,hij⟩
  have nc₀ : (1:ℝ) < Fintype.card V := by exact_mod_cast nc
  have ncp : (0:ℝ) < (Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  unfold pairScale
  apply (eq_div_iff ncp.ne').mpr
  have hc : ∀ a : V, (univ.erase a : Finset V).card = Fintype.card V - 1 := by simp
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one,hc,Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at E
  simpa only [Nat.cast_one] using E.symm

theorem sum_two_entries_erase {i j : V} (hij : i ≠ j) (g : V × V → ℝ) :
    (∑ p : Equiv.Perm V, g (p i,p j)) =
      pairScale V * (∑ a : V, ∑ b ∈ univ.erase a, g (a,b)) := by
  rw [sum_two_entries hij g,card_eq_pairScale hij,sum_pairs_erase]

theorem sum_one_entry {i j : V} (hij : i ≠ j) (g : V → ℝ) :
    (∑ p : Equiv.Perm V, g (p i)) =
      pairScale V * ((Fintype.card V:ℝ)-1) * (∑ a : V, g a) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have E := sum_two_entries_erase hij (fun q => g q.1)
  have hc : ∀ a : V, (univ.erase a : Finset V).card = Fintype.card V - 1 := by simp
  simp only [sum_const,nsmul_eq_mul,hc,Nat.cast_sub hn,← mul_sum] at E
  rw [E]
  ring

#print axioms sum_one_entry
end UniformMoments

section Covariance
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem assignment_second_moment (A : V → V → ℝ)
    (hrow : ∀ i, ∑ a, A i a = 0) (hcol : ∀ a, ∑ i, A i a = 0) :
    (∑ p : Equiv.Perm V, (assignment A p)^2) =
      pairScale V * (Fintype.card V:ℝ) * (∑ i, ∑ a, (A i a)^2) := by
  classical
  have two {i j : V} (hne : i ≠ j) :
      (∑ p : Equiv.Perm V, A i (p i)*A j (p j)) =
        -(pairScale V) * (∑ a, A i a*A j a) := by
    have H := sum_two_entries_erase hne (fun q => A i q.1*A j q.2)
    change (∑ p : Equiv.Perm V, A i (p i)*A j (p j)) =
        pairScale V * (∑ a : V, ∑ b ∈ univ.erase a, A i a*A j b) at H
    rw [H]
    simp_rw [← mul_sum]
    have E (a : V) : (∑ b ∈ univ.erase a, A j b) = -A j a := by
      have e := sum_erase_add univ (A j) (mem_univ a)
      rw [hrow j] at e
      linarith
    simp_rw [E,mul_neg,sum_neg_distrib]
    ring
  have one (i : V) :
      (∑ p : Equiv.Perm V, A i (p i)*A i (p i)) =
        pairScale V * ((Fintype.card V:ℝ)-1) * (∑ a, (A i a)^2) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have H := sum_one_entry hj.symm (fun a => A i a * A i a)
    simpa only [pow_two] using H
  have last (i : V) :
      (∑ j ∈ univ.erase i, ∑ a, A i a*A j a) = -(∑ a, (A i a)^2) := by
    rw [sum_comm]
    have E (a : V) : (∑ j ∈ univ.erase i, A j a) = -A i a := by
      have e := sum_erase_add univ (fun j => A j a) (mem_univ i)
      rw [hcol a] at e
      linarith
    simp_rw [← mul_sum,E,mul_neg,← pow_two,sum_neg_distrib]
  calc
    _ = ∑ p : Equiv.Perm V, ∑ i, ∑ j, A i (p i)*A j (p j) := by
      unfold assignment
      simp only [pow_two,sum_mul,mul_sum]
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ = ∑ i, ∑ j, ∑ p : Equiv.Perm V, A i (p i)*A j (p j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ i, pairScale V * (Fintype.card V:ℝ) * (∑ a, (A i a)^2) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_erase_add univ _ (mem_univ i),one]
      have hsum : (∑ j ∈ univ.erase i, ∑ p : Equiv.Perm V, A i (p i)*A j (p j)) =
          -(pairScale V) * (∑ j ∈ univ.erase i, ∑ a, A i a*A j a) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        exact two (ne_of_mem_erase hj).symm
      rw [hsum,last]
      ring
    _ = _ := by rw [mul_sum]

#print axioms assignment_second_moment
end Covariance

section MatrixEnergy
variable {V I : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype I]

omit [Nontrivial V] in
theorem assignment_swap_diff (A : V → V → ℝ) (p : Equiv.Perm V)
    {i j : V} (hne : i ≠ j) :
    assignment A (p*Equiv.swap i j) - assignment A p =
      (A i (p j)-A j (p j)) - (A i (p i)-A j (p i)) := by
  classical
  unfold assignment
  let S : Finset V := (univ.erase i).erase j
  have hj : j ∈ (univ : Finset V).erase i := by simp [hne.symm]
  have hsum (g : V → ℝ) : (∑ z, g z) = ∑ z ∈ S, g z + g j + g i := by
    rw [sum_erase_add _ _ hj,sum_erase_add _ _ (mem_univ i)]
  rw [hsum (fun z => A z ((p*Equiv.swap i j) z)),hsum (fun z => A z (p z))]
  have e : (∑ z ∈ S, A z ((p*Equiv.swap i j) z)) = ∑ z ∈ S, A z (p z) := by
    apply sum_congr rfl
    intro z hz
    have hz' := mem_erase.mp hz
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hz'.2) hz'.1]
  rw [e]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

omit [Nontrivial V] in
theorem assignment_swap_second (A : V → V → ℝ) (hrow : ∀ i, ∑ a, A i a = 0)
    {i j : V} (hne : i ≠ j) :
    (∑ p : Equiv.Perm V, (assignment A (p*Equiv.swap i j)-assignment A p)^2) =
      2 * pairScale V * (Fintype.card V:ℝ) * (∑ a, (A j a - A i a)^2) := by
  classical
  let u (a : V) := A i a - A j a
  have hu : ∑ a, u a = 0 := by simp [u,sum_sub_distrib,hrow]
  simp_rw [assignment_swap_diff A _ hne]
  change (∑ p : Equiv.Perm V, (u (p j)-u (p i))^2) = _
  have E := sum_two_entries_erase hne (fun q => (u q.2-u q.1)^2)
  change (∑ p : Equiv.Perm V, (u (p j)-u (p i))^2) =
    pairScale V * (∑ a : V, ∑ b ∈ univ.erase a, (u b-u a)^2) at E
  rw [E]
  have e (a : V) : (∑ b ∈ univ.erase a, (u b-u a)^2) = ∑ b, (u b-u a)^2 := by
    simp
  simp_rw [e]
  have E' : (∑ a : V, ∑ b : V, (u b-u a)^2) =
      2*(Fintype.card V:ℝ)*(∑ a, (u a)^2) := by
    calc
      _ = ∑ a : V, ∑ b : V, ((u a)^2 + (u b)^2 - 2*u a*u b) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,
          sum_const,card_univ,nsmul_eq_mul,hu,mul_zero]
        ring
  rw [E']
  have ef (a : V) : (u a)^2 = (A j a - A i a)^2 := by unfold u; ring
  simp_rw [ef]
  ring

#print axioms assignment_swap_second
end MatrixEnergy

section CenterAssignment
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem pairScale_pos : 0 < pairScale V := by
  have H : (1:ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.one_lt_card
  have E : (0:ℝ) < Fintype.card (Equiv.Perm V) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  unfold pairScale
  positivity

theorem forall_mean_zero_center (A : V → V → ℝ)
    (h : ∑ p : Equiv.Perm V, assignment A p = 0) :
    ∃ B : V → V → ℝ, (∀ p, assignment A p=assignment B p) ∧
      (∀ i, ∑ a, B i a = 0) ∧ (∀ a, ∑ i, B i a = 0) := by
  let n : ℝ := Fintype.card V
  have hn : 1 < n := by
    change (1:ℝ) < (Fintype.card V:ℝ)
    exact_mod_cast (Fintype.one_lt_card (α:=V))
  have hp : 0 < pairScale V * (n-1) := mul_pos pairScale_pos (by linarith)
  have eq : (∑ p : Equiv.Perm V, assignment A p) =
      pairScale V*(n-1) * (∑ i, ∑ a, A i a) := by
    unfold assignment
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    obtain ⟨j,hj⟩ := exists_ne i
    exact sum_one_entry hj.symm (A i)
  rw [h] at eq
  have h0 : (∑ i, ∑ a, A i a)=0 := (mul_eq_zero.mp eq.symm).resolve_left hp.ne'
  have h0' : (∑ a, ∑ i, A i a)=0 := by rwa [sum_comm]
  let R (i : V) := (∑ a, A i a)/n
  let C (a : V) := (∑ i, A i a)/n
  let B (i a : V) := A i a - R i - C a
  refine ⟨B,?_,?_,?_⟩
  · intro p
    have ep := Equiv.sum_comp p C
    unfold assignment
    simp only [B,sum_sub_distrib,ep,R,C, ← sum_div,h0,h0',zero_div,sub_zero]
  · intro i
    have e : (∑ _ : V, R i) = ∑ a, A i a := by
      simp only [sum_const,card_univ,nsmul_eq_mul,R]
      change n*((∑ a, A i a)/n) = _
      field_simp
    simp only [B,sum_sub_distrib,e,C, ← sum_div,h0',zero_div,sub_self]
  · intro a
    have e : (∑ _ : V, C a) = ∑ i, A i a := by
      simp only [sum_const,card_univ,nsmul_eq_mul,C]
      change n*((∑ i, A i a)/n) = _
      field_simp
    simp only [B,sum_sub_distrib,e,R, ← sum_div,h0,zero_div,sub_self,sub_zero]

#print axioms forall_mean_zero_center
end CenterAssignment

section FinPath
theorem one_label_poincare_fin (n : ℕ) (f : Fin (n+1) → ℝ)
    (h : ∑ i, f i = 0) :
    2*(∑ i, (f i)^2) ≤ ∑ j : Fin n,
      edgeWeight (n+1) (j.val+1)*(f j.succ-f j.castSucc)^2 := by
  let u (j : ℕ) : ℝ := if h : j < n+1 then f ⟨j,h⟩ else 0
  have uv (j : Fin (n+1)) : u j.val=f j := by
    unfold u
    rw [dite_eq_left j.isLt]
  have E := one_label_poincare (n+1) (by omega) u (by
    simp only [← Fin.sum_univ_eq_sum_range,uv]
    exact h)
  simp only [← Fin.sum_univ_eq_sum_range,uv] at E
  rw [Fin.sum_univ_castSucc (fun j : Fin (n+1) =>
    edgeWeight (n+1) (j.val+1)*(u (j.val+1)-f j)^2)] at E
  have e : edgeWeight (n+1) ((Fin.last n).val+1)=0 := by simp [edgeWeight]
  simp only [e,zero_mul,add_zero] at E
  have ea (j : Fin n) : u (j.val + 1)=f j.succ := uv j.succ
  simpa only [ea,Fin.val_castSucc] using E

def adjSwap {n : ℕ} (j : Fin n) : Equiv.Perm (Fin (n+1)) :=
  Equiv.swap j.castSucc j.succ

def permEnergy (n : ℕ) (f : Equiv.Perm (Fin (n+1)) → ℝ) : ℝ :=
  energySmall (fun j : Fin n => adjSwap j) (fun j => edgeWeight (n+1) (j.val+1)) f

theorem assignment_path_energy (n : ℕ)
    (A : Fin (n+1) → Fin (n+1) → ℝ) (hrow : ∀ i, ∑ a, A i a = 0) : permEnergy n (assignment A) =
      (2*pairScale (Fin (n+1))*(Fintype.card (Fin (n+1)):ℝ)) *
        ∑ a, ∑ j : Fin n, edgeWeight (n+1) (j.val+1)*(A j.succ a - A j.castSucc a)^2  := by
    unfold permEnergy energySmall
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hn' (j : Fin n) : j.castSucc ≠ j.succ := by
      intro e
      have := congrArg Fin.val e
      simp at this
    simp_rw [adjSwap,assignment_swap_second A hrow (hn' _)]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro j _
    ring

theorem assignment_path_poincare (n : ℕ) (hn : 0 < n)
    (A : Fin (n+1) → Fin (n+1) → ℝ)
    (hrow : ∀ i, ∑ a, A i a = 0) (hcol : ∀ a, ∑ i, A i a = 0) :
    4*(∑ p : Equiv.Perm (Fin (n+1)), (assignment A p)^2) ≤ permEnergy n (assignment A) := by
  let _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [assignment_second_moment A hrow hcol]
  have H (a : Fin (n+1)) := one_label_poincare_fin n (fun i => A i a) (hcol a)
  have hc : 0 ≤ 2*pairScale (Fin (n+1))*(Fintype.card (Fin (n+1)):ℝ) := by
    have := pairScale_pos (V:=Fin (n+1))
    positivity
  rw [assignment_path_energy n A hrow]
  have hh :
      2*(∑ i : Fin (n+1), ∑ a : Fin (n+1), (A i a)^2) ≤
        ∑ a, ∑ j : Fin n, edgeWeight (n+1) (j.val+1)*(A j.succ a-A j.castSucc a)^2 := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum (fun a _ => H a)
  have := mul_le_mul_of_nonneg_left hh hc
  linarith

#print axioms assignment_path_poincare
end FinPath

section Transport
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem perm_congr_mul (e : V ≃ W) (p q : Equiv.Perm V) :
    e.permCongr (p*q) = e.permCongr p * e.permCongr q := by
  ext i
  simp [Equiv.Perm.mul_apply]

omit [Fintype V] [Fintype W] in
theorem perm_congr_swap (e : V ≃ W) (i j : V) :
    e.permCongr (Equiv.swap i j) = Equiv.swap (e i) (e j) := by
  ext a
  obtain ⟨b,rfl⟩ := e.surjective a
  by_cases h : b=i <;> by_cases hj : b=j <;> simp [Equiv.swap_apply_def,h,hj]

omit [DecidableEq V] [DecidableEq W] in
theorem assignment_transport (e : V ≃ W) (A : W → W → ℝ) (p : Equiv.Perm V) :
    assignment A (e.permCongr p) = assignment (fun i a => A (e i) (e a)) p := by
  unfold assignment
  have E := Equiv.sum_comp e (fun i => A i ((e.permCongr p) i))
  simpa using E.symm

theorem complement_transport (e : V ≃ W) (v : Equiv.Perm V → ℝ)
    (hv : IsComplement v) : IsComplement (fun p => v (e.permCongr.symm p)) := by
  intro A
  have E := Equiv.sum_comp e.permCongr (fun p => v (e.permCongr.symm p)*assignment A p)
  simp only [Equiv.symm_apply_apply, assignment_transport] at E
  exact E.symm.trans (hv _)

#print axioms complement_transport
end Transport

section Last
theorem adjSwap_cast_option {n : ℕ} (j : Fin n) :
    (finSuccEquivLast (n:=n+1)).permCongr (adjSwap j.castSucc) =
      (adjSwap j).optionCongr := by
  unfold adjSwap
  rw [perm_congr_swap, Equiv.optionCongr_swap]
  have e : j.castSucc.succ = j.succ.castSucc := by ext; rfl
  simp only [e,finSuccEquivLast_castSucc]

#print axioms adjSwap_cast_option
end Last

theorem assignment_complement_mean {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (v : Equiv.Perm V → ℝ) (hv : IsComplement v) : ∑ p, v p = 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  let A (j a : V) := if j=i then (1:ℝ) else 0
  have E (p : Equiv.Perm V) : assignment A p = 1 := by simp [assignment,A]
  simpa only [E,mul_one] using hv A

/-- Scalar interchange Poincaré (energy here counts every directed edge;
the Dirichlet form divides by two). At equality all scalar functions
come from the one-label subspace. -/
theorem interchange_poincare (n : ℕ) (f : Equiv.Perm (Fin (n+1)) → ℝ)
    (hf : ∑ p, f p = 0) :
    4*(∑ p, (f p)^2) ≤ permEnergy n f ∧
      (permEnergy n f = 4*(∑ p, (f p)^2) → ∃ A : Fin (n+1) → Fin (n+1) → ℝ,
        ∀ p, f p=assignment A p) := by
  induction n with
  | zero =>
    have e (p : Equiv.Perm (Fin (0+1))) : f p=0 := by
      have hh : (∑ q : Equiv.Perm (Fin (0+1)), f q) = f p := by
        have hU : (univ : Finset (Equiv.Perm (Fin (0+1)))) = {p} :=
          by
            ext q
            simp only [mem_univ,mem_singleton,true_iff]
            apply Equiv.ext
            intro i
            apply Fin.ext
            have hq := (q i).isLt
            have hp := (p i).isLt
            omega
        rw [hU,sum_singleton]
      exact hh.symm.trans hf
    refine ⟨?_,fun _ => ⟨fun _ _ => 0,fun p => by simp [assignment,e]⟩⟩
    simp [e,permEnergy,energySmall]
  | succ n ih =>
    let _ : Nontrivial (Fin (n+1+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨A,v,hAv,hv⟩ := exists_assignment_complement f
    have mv : ∑ p, v p = 0 := assignment_complement_mean v hv
    have ma : ∑ p, assignment A p = 0 := by
      simp_rw [hAv,sum_add_distrib,mv,add_zero] at hf
      exact hf
    obtain ⟨B,hB,hrow,hcol⟩ := forall_mean_zero_center A ma
    have fB (p : Equiv.Perm (Fin (n+1+1))) : f p = assignment B p + v p := by rw [hAv,hB]
    have HA := assignment_path_poincare (n+1) (by omega) B hrow hcol
    let e := (finSuccEquivLast (n:=n+1)).permCongr
    let v' (p : Equiv.Perm (Option (Fin (n+1)))) := v (e.symm p)
    have hC : IsComplement v' := complement_transport finSuccEquivLast v hv
    let w (j : Fin n) := edgeWeight (n+1) (j.val+1)
    let w' (j : Fin n) := edgeWeight (n+1+1) (j.val+1)
    let s (j : Fin n) := adjSwap j
    let ε : ℝ := 1/((n:ℝ)+1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have wdom (j : Fin n) : (1+ε)*w j ≤ w' j := by
      simpa [ε,w,w'] using weighted_truncation (n+1) (j.val+1) (by omega)
    have HH := truncated_interchange_gap s w w' 4 ε wdom hε.le
      (fun f' hf' => (ih f' hf').1) v' (complement_slice_mean v' hC)
    have fsum : (∑ p, (v' p)^2) = ∑ p, (v p)^2 := Equiv.sum_comp e.symm (fun p => (v p)^2)
    rw [fsum] at HH
    have hrest : energyOmitLast s w' v' =
        ∑ p, ∑ j : Fin n, w' j * (v (p*adjSwap j.castSucc)-v p)^2 := by
      unfold energyOmitLast
      have ee := Equiv.sum_comp e (fun p => ∑ j : Fin n, w' j*(v' (p*(s j).optionCongr)-v' p)^2)
      rw [← ee]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro j _
      have eg : e (adjSwap j.castSucc) = (s j).optionCongr := adjSwap_cast_option j
      rw [← eg]
      dsimp only [v']
      change w' j * (v (e.symm (e p * e (adjSwap j.castSucc)))-v (e.symm (e p)))^2 = _
      have em : e (p*adjSwap j.castSucc) = e p * e (adjSwap j.castSucc) :=
        perm_congr_mul finSuccEquivLast p (adjSwap j.castSucc)
      rw [← em,e.symm_apply_apply,e.symm_apply_apply]
    rw [hrest] at HH
    have en_rest : (∑ p, ∑ j : Fin n, w' j*(v (p*adjSwap j.castSucc)-v p)^2) ≤ permEnergy (n+1) v := by
      unfold permEnergy energySmall
      apply sum_le_sum
      intro p _
      rw [Fin.sum_univ_castSucc]
      apply le_add_of_nonneg_right
      unfold edgeWeight
      have hlast : ((Fin.last n).val:ℝ) = n := rfl
      norm_num [Fin.val_last]
      positivity
    have HV := HH.trans en_rest
    have he : permEnergy (n+1) f = permEnergy (n+1) (assignment B) + permEnergy (n+1) v := by
      have eF : f = fun p => assignment B p + v p := funext fB
      rw [eF]
      exact assignment_energy_split _ _ _ _ hv
    have hs : (∑ p, (f p)^2) =
        (∑ p, (assignment B p)^2) + (∑ p, (v p)^2) := by
      simp_rw [fB]
      exact assignment_variance_split B v hv
    have hnn : 0 ≤ ∑ p, (v p)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have ng := mul_nonneg hε.le hnn
    refine ⟨?_,?_⟩
    · rw [he,hs]
      nlinarith
    · intro hedge
      have hz : (∑ p, (v p)^2)=0 := by
        by_contra! hne
        have H := mul_pos hε (lt_of_le_of_ne hnn hne.symm)
        rw [he,hs] at hedge
        nlinarith
      have hv0 (p : Equiv.Perm (Fin (n+1+1))) : v p=0 := by
        have H := single_le_sum (f:=fun p => (v p)^2) (fun _ _ => sq_nonneg _) (mem_univ p)
        rw [hz] at H
        have E : (v p)^2=0 := le_antisymm H (sq_nonneg _)
        rw [pow_two] at E
        exact (mul_eq_zero.mp E).elim id id
      exact ⟨B,fun p => by rw [fB,hv0,add_zero]⟩

#print axioms interchange_poincare

theorem one_label_equality_affine (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ)
    (hf : ∑ i ∈ range n, f i = 0)
    (he : (∑ r ∈ range n, edgeWeight n (r+1)*(f (r+1)-f r)^2) =
          2*(∑ i ∈ range n, (f i)^2)) :
    ∃ c : ℝ, ∀ i < n, f i = f 0 + (i:ℝ)*c := by
  let g (r : ℕ) := f (r+1)-f r
  let T (i j : ℕ) := ((j:ℝ)-i)*(∑ r ∈ Ico i j, (g r)^2) - (f j-f i)^2
  have hp (i j : ℕ) (h : i+1 ≤ j) : 0 ≤ T i j :=
    sub_nonneg.mpr (interval_path_energy f i j (Nat.le_succ i |>.trans h))
  have hz : (∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, T i j) = 0 := by
    simp only [T,sum_sub_distrib]
    rw [sum_interval_bounds,he,unordered_path_variance,hf]
    ring
  have h0 : 0 ∈ range n := mem_range.mpr (by omega)
  have hN : n-1 ∈ Ico 1 n := mem_Ico.mpr ⟨by omega,by omega⟩
  have ht : T 0 (n-1)=0 := by
    have H := single_le_sum (f:=fun i => ∑ j ∈ Ico (i+1) n, T i j)
      (fun i _ => sum_nonneg (fun j hj => hp i j (mem_Ico.mp hj).1)) h0
    have H' := single_le_sum (f:=fun j => T 0 j) (fun j hj => hp 0 j (mem_Ico.mp hj).1) hN
    rw [hz] at H
    exact le_antisymm (H'.trans H) (hp 0 (n-1) (by omega))
  let N := n-1
  have hNpos : 0 < (N:ℝ) := by
    change 0 < ((n-1:ℕ):ℝ)
    exact_mod_cast (show 0 < n-1 by omega)
  let c : ℝ := (f N-f 0)/N
  have hsum : (∑ r ∈ range N, g r) = f N-f 0 := sum_range_sub f N
  have hsq : (N:ℝ)*(∑ r ∈ range N, (g r)^2) = (f N-f 0)^2 := by
    have E := sub_eq_zero.mp ht
    simpa [T,N,Nat.Ico_zero_eq_range] using E
  have hz' : (∑ r ∈ range N, (g r-c)^2)=0 := by
    have E : (∑ r ∈ range N, (g r-c)^2) =
        (∑ r ∈ range N, (g r)^2) - 2*c*(f N-f 0) + N*c^2 := by
      calc
        _ = ∑ r ∈ range N, ((g r)^2 - (2*c)*g r + c^2) := by
          apply sum_congr rfl
          intro r _
          ring
        _ = _ := by
          simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hsum,
            sum_const,card_range,nsmul_eq_mul]
    rw [E]
    have hn' := hNpos.ne'
    unfold c
    field_simp
    linear_combination hsq
  have hg (r : ℕ) (hr : r < N) : g r = c := by
    have H := single_le_sum (f:=fun r => (g r-c)^2)
      (fun j _ => sq_nonneg (g j-c)) (mem_range.mpr hr)
    rw [hz'] at H
    have E : (g r-c)^2=0 := le_antisymm H (sq_nonneg _)
    rw [pow_two] at E
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).elim id id)
  refine ⟨c, ?_⟩
  intro i hi
  have E : (∑ r ∈ range i, g r) = ∑ _ ∈ range i, c :=
    sum_congr rfl (fun r hr => hg r (by have := mem_range.mp hr; dsimp [N]; omega))
  rw [sum_range_sub f i, sum_const,card_range,nsmul_eq_mul] at E
  linarith

#print axioms one_label_equality_affine

theorem one_label_equality_fin (n : ℕ) (hn : 0 < n) (f : Fin (n+1) → ℝ)
    (hf : ∑ i, f i = 0)
    (he : (∑ j : Fin n, edgeWeight (n+1) (j.val+1)*(f j.succ-f j.castSucc)^2) =
          2*(∑ i, (f i)^2)) :
    ∃ c : ℝ, ∀ i : Fin (n+1), f i = c*((i.val:ℝ)-(n:ℝ)/2) := by
  let u (j : ℕ) : ℝ := if h : j < n+1 then f ⟨j,h⟩ else 0
  have uv (j : Fin (n+1)) : u j.val=f j := by unfold u; rw [dite_eq_left j.isLt]
  have ea (j : Fin n) : u (j.val + 1)=f j.succ := uv j.succ
  have hsum : (∑ i ∈ range (n+1), u i)=0 := by
    simpa only [← Fin.sum_univ_eq_sum_range,uv] using hf
  have he' : (∑ r ∈ range (n+1), edgeWeight (n+1) (r+1)*(u (r+1)-u r)^2) =
      2*(∑ i ∈ range (n+1), (u i)^2) := by
    simp only [← Fin.sum_univ_eq_sum_range,uv]
    rw [Fin.sum_univ_castSucc (fun j : Fin (n+1) =>
      edgeWeight (n+1) (j.val+1)*(u (j.val+1)-f j)^2)]
    have e : edgeWeight (n+1) ((Fin.last n).val+1)=0 := by simp [edgeWeight]
    simpa only [e,zero_mul,add_zero,Fin.val_castSucc,ea] using he
  obtain ⟨c,hc⟩ := one_label_equality_affine (n+1) (by omega) u hsum he'
  have u0 : u 0 = f 0 := uv (0 : Fin (n+1))
  have fc (i : Fin (n+1)) : f i = f 0 + (i.val:ℝ)*c := by
    simpa only [uv,u0] using hc i.val i.isLt
  have E : (∑ i : Fin (n+1), (i.val:ℝ)) = ((n:ℝ)+1)*(n:ℝ)/2 := by
    rw [Fin.sum_univ_eq_sum_range,range_cast_sum,Nat.cast_succ]
    ring
  have Esum : (∑ i : Fin (n+1), f i) = ∑ i : Fin (n+1), (f 0+(i.val:ℝ)*c) :=
    sum_congr rfl (fun i _ => fc i)
  rw [Esum,sum_add_distrib,← sum_mul] at hf
  rw [E,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_succ] at hf
  have hnp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hs : f 0 + n/2*c = 0 := by
    apply (mul_left_cancel₀ hnp.ne')
    nlinarith
  exact ⟨c,fun i => by rw [fc i]; linarith⟩

/-- Equality in the scalar interchange inequality identifies precisely the
position-linear component needed for Hilbert embedding rigidity. -/
theorem interchange_linear_rigidity (n : ℕ) (hn : 0 < n)
    (f : Equiv.Perm (Fin (n+1)) → ℝ) (hf : ∑ p, f p = 0)
    (he : permEnergy n f = 4*(∑ p, (f p)^2)) :
    ∃ c : Fin (n+1) → ℝ, ∀ p,
      f p = ∑ i : Fin (n+1), c (p i)*((i.val:ℝ)-(n:ℝ)/2) := by
  classical
  let _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨A,hA⟩ := (interchange_poincare n f hf).2 he
  obtain ⟨B,hB,hrow,hcol⟩ :=
    forall_mean_zero_center A (by simpa only [← hA] using hf)
  have fB : f=assignment B := funext (fun p => (hA p).trans (hB p))
  rw [fB,assignment_path_energy n B hrow,assignment_second_moment B hrow hcol] at he
  let C := 2*pairScale (Fin (n+1))*(Fintype.card (Fin (n+1)):ℝ)
  have cp : 0 < C := by
    have := pairScale_pos (V:=Fin (n+1))
    unfold C
    positivity
  let D (a : Fin (n+1)) := (∑ j : Fin n, edgeWeight (n+1) (j.val+1)*(B j.succ a - B j.castSucc a)^2) -
    2*(∑ i : Fin (n+1), (B i a)^2)
  have nn (a : Fin (n+1)) : 0 ≤ D a :=
    sub_nonneg.mpr (one_label_poincare_fin n _ (hcol a))
  have hd : (∑ a, D a) = 0 := by
    have ex : C*(∑ a, D a) = 0 := by
      unfold D C
      simp only [sum_sub_distrib,← mul_sum,mul_sub]
      rw [sum_comm (f:=fun a i => (B i a)^2)]
      linarith
    exact (mul_eq_zero.mp ex).resolve_left cp.ne'
  have de (a : Fin (n+1)) : D a=0 := by
    have e := single_le_sum (f:=D) (fun b _ => nn b) (mem_univ a)
    rw [hd] at e
    exact le_antisymm e (nn a)
  have cc (a : Fin (n+1)) := one_label_equality_fin n hn (fun i => B i a) (hcol a)
    (sub_eq_zero.mp (de a))
  choose c hc using cc
  refine ⟨c,fun p => ?_⟩
  rw [fB]
  unfold assignment
  exact sum_congr rfl fun i _ => hc (p i) i

#print axioms interchange_linear_rigidity
end KiwiLean.Wave36_5Induction
