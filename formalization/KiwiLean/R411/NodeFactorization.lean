import KiwiLean.R411.NodeProducts
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Ordered simple roots and normalized node products -/

noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Finset

variable {m : ℕ} {p : ℝ[X]} {x : Fin m → ℝ} {B : ℝ}

def OrderedRoots (p : ℝ[X]) (x : Fin m → ℝ) : Prop :=
  StrictAnti x ∧ (∀ i, x i ∈ Set.Ioo (-1) 1) ∧ ∀ i, p.eval (x i) = 0

theorem OrderedRoots.derivative {u : Fin (m+1) → ℝ} (hu : OrderedRoots p u) :
    ∃ v : Fin m → ℝ, OrderedRoots p.derivative v := by
  have hh (i : Fin m) :
      ∃ y ∈ Set.Ioo (u i.succ) (u i.castSucc), p.derivative.eval y = 0 :=
    exists_hasDerivAt_eq_zero (f := fun x => p.eval x)
      (hu.1 (by simp)) (fun t _ => (p.hasDerivAt t).continuousAt.continuousWithinAt) ((hu.2.2 i.succ).trans (hu.2.2 i.castSucc).symm)
      (fun t _ => p.hasDerivAt t)
  choose v hv hv' using hh
  refine ⟨v,?_,?_,hv'⟩
  · intro i j hij
    exact (hv j).2.trans_le ((hu.1.antitone (show i.succ ≤ j.castSucc from hij)).trans
      (hv i).1.le)
  · intro i
    exact ⟨(hu.2.1 i.succ).1.trans (hv i).1,(hv i).2.trans (hu.2.1 i.castSucc).2⟩

private def normalizedProduct (x : Fin m → ℝ) : ℝ[X] :=
  ∏ i, (X-C (x i))*C ((1-x i)⁻¹)

private theorem norm_degree (x : Fin m → ℝ) : (normalizedProduct x).natDegree ≤ m := by
  unfold normalizedProduct
  refine le_trans (natDegree_prod_le ..) ?_
  refine le_trans (b := ∑ _ : Fin m, 1) (sum_le_sum fun i _ => ?_) (by simp)
  exact natDegree_mul_le.trans (by simp)

theorem OrderedRoots.factorization (hx : OrderedRoots p x) (hd : p.natDegree ≤ m) :
    p = C (p.eval 1) * normalizedProduct x := by
  classical
  have h1 (i) : 1-x i ≠ 0 := (sub_pos.mpr (hx.2.1 i).2).ne'
  let s := univ.image x
  have hs : (1:ℝ) ∉ s := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact h1 i (by rw [hi,sub_self])
  have hc : s.card = m := by simp [s,card_image_of_injective _ hx.1.injective]
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 1 s)
  · intro t ht
    rw [eval_mul,eval_C,normalizedProduct,eval_prod]
    rcases mem_insert.mp ht with h|h
    · subst t
      simp [eval_mul,h1]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [hx.2.2 i,prod_eq_zero (mem_univ i) (by simp),mul_zero]
  · rw [card_insert_of_notMem hs,hc]
    have hn := natDegree_mul_le (p := C (p.eval 1)) (q := normalizedProduct x)
    rw [natDegree_C,zero_add] at hn
    exact Nat.lt_succ_of_le (max_le hd (hn.trans (norm_degree x)))

theorem OrderedRoots.recenter (hx : OrderedRoots p x) (hd : p.natDegree ≤ m)
    (hb : 0 < B) (t : ℝ) :
    p.eval (1-t/B) = p.eval 1 * Q (fun i => B*(1-x i)) t := by
  conv => lhs; rw [hx.factorization hd,eval_mul,eval_C,normalizedProduct,eval_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  have hi := sub_pos.mpr (hx.2.1 i).2
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_C]
  field_simp
  ring

theorem OrderedRoots.sum_zero (hx : OrderedRoots p x) (hd : p.natDegree ≤ m)
    (hp : p.eval 1 ≠ 0) (hn : ∀ t, p.eval t = 0 → p.eval (-t) = 0) :
    (∑ i, x i) = 0 := by
  classical
  let s := univ.image x
  have hs : s.image Neg.neg = s := by
    have hh (t : ℝ) (ht : t ∈ s) : -t ∈ s := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      have he := hn _ (hx.2.2 i)
      conv at he => lhs; rw [hx.factorization hd,eval_mul,eval_C,normalizedProduct,eval_prod]
      obtain ⟨j,hj,h⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp)
      rw [eval_mul,eval_sub,eval_X,eval_C,eval_C] at h
      have h0 := (sub_pos.mpr (hx.2.1 j).2).ne'
      exact mem_image.mpr ⟨j,hj,(sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (inv_ne_zero h0))).symm⟩
    ext t
    constructor
    · intro ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact hh y hy
    · exact fun ht => mem_image.mpr ⟨-t,hh t ht,neg_neg t⟩
  have he : (∑ i, x i) = ∑ t ∈ s, t := by unfold s; rw [sum_image hx.1.injective.injOn]
  have hh : (∑ t ∈ s, t) = ∑ t ∈ s, -t := by
    conv => lhs; rw [← hs]
    exact sum_image neg_injective.injOn
  rw [sum_neg_distrib] at hh
  linarith

#print axioms OrderedRoots.derivative
#print axioms OrderedRoots.recenter
#print axioms OrderedRoots.sum_zero
end KiwiLean.R411.Central
