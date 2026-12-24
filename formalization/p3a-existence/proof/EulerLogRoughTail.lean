import EulerLogUniformBound
import Mathlib.Analysis.PSeries

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem finite_square_reciprocal_tail_small (ε : ℝ) (hε : 0<ε) :
    ∃ L : ℕ, ∀ T : Finset ℕ, (∀ n∈T,L<n) → ∑ n∈T,1/(n:ℝ)^2≤ε := by
  classical
  have H := (Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp H ε hε
  refine ⟨S.sup id,fun T hT => ?_⟩
  have hd : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro n hnt hns
    exact (not_lt_of_ge (Finset.le_sup (f:=id) hns)) (hT n hnt)
  have he := hS T hd
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))] at he
  exact he.le

theorem euler_log_rough_tail_square (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (he : ∀ n,¬n.primeFactors⊆S → e n=0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ L : ℕ, ∀ (T : Finset ℕ) (r : ℝ) (_hr : 0≤r) (_hr1 : r≤1) (N : ℕ),
      (∀ n∈T, 0<n ∧ n≤N ∧ ¬n.primeFactors⊆S∪Finset.range (L+1)) →
      (∑ n∈T,‖-(complexArithmetic e*reciprocalIndex) n‖^2*r^(2*n))
      ≤ ε*∑ n∈Finset.Icc 1 N,‖-(complexArithmetic e*reciprocalIndex) n‖^2*r^(2*n) := by
  classical
  obtain ⟨L,hL⟩ := finite_square_reciprocal_tail_small ε hε
  refine ⟨L,?_⟩
  intro T r hr hr1 N hT
  let c (n : ℕ) := ‖-(complexArithmetic e*reciprocalIndex) n‖^2*r^(2*n)
  have H (n : T) : ∃ a m : ℕ, a≠0 ∧ m≠0 ∧ n.val=a*m ∧
      a.primeFactors⊆S ∧ Disjoint m.primeFactors S := signed_smooth_split_exists n.val
        (Nat.ne_of_gt (hT n.val n.property).1) S
  choose a m hA hM hEq hAS hMS using H
  let U := Finset.Icc 1 N
  let V := Finset.Icc (L+1) N
  have hU (n : T) : a n∈U := by
    have HN := (hT n.val n.property).2.1
    rw [hEq n] at HN
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hA n),
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hM n))).trans HN⟩
  have hV (n : T) : m n∈V := by
    have HN := (hT n.val n.property).2.1
    rw [hEq n] at HN
    refine Finset.mem_Icc.mpr ⟨?_,(Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hA n))).trans HN⟩
    by_contra hn
    apply (hT n.val n.property).2.2
    rw [hEq n,Nat.primeFactors_mul (hA n) (hM n)]
    intro p hp
    rcases Finset.mem_union.mp hp with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (hAS n hf))
    · have hp' := Nat.le_of_dvd (Nat.pos_of_ne_zero (hM n)) (Nat.dvd_of_mem_primeFactors hf)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by omega)))
  let F (n : T) : ℕ×ℕ := (a n,m n)
  have hF : Function.Injective F := by
    intro n w h
    apply Subtype.ext
    have H₁ := congrArg Prod.fst h
    have H₂ := congrArg Prod.snd h
    change a n=a w at H₁
    change m n=m w at H₂
    rw [hEq n,hEq w,H₁,H₂]
  let g (p : ℕ×ℕ) : ℝ := c p.1*(1/(p.2:ℝ)^2)
  have hterm (n : T) : c n.val≤g (F n) := by
    change c n.val≤c (a n)*(1/(m n:ℝ)^2)
    have h := (Nat.le_mul_of_pos_right (a n) (Nat.pos_of_ne_zero (hM n)))
    rw [←hEq n] at h
    have hrp : r^(2*n.val)≤r^(2*a n) := pow_le_pow_of_le_one hr hr1 (Nat.mul_le_mul_left 2 h)
    conv_lhs => unfold c; rw [hEq n,euler_log_smooth_times_rough e S he _ _ (hA n) (hM n) (hMS n)]
    rw [norm_div,Complex.norm_natCast,div_pow]
    rw [← hEq n]
    have HH := mul_le_mul_of_nonneg_left hrp
      (show 0≤‖-(complexArithmetic e*reciprocalIndex) (a n)‖^2/(m n:ℝ)^2 by positivity)
    refine HH.trans_eq ?_
    unfold c
    ring
  change (∑ n∈T,c n)≤ε*∑ n∈U,c n
  rw [←Finset.sum_attach T]
  calc
    _ ≤ ∑ n∈T.attach,g (F n) := Finset.sum_le_sum (fun n _ => hterm n)
    _ = ∑ p∈T.attach.image F,g p := (Finset.sum_image (f:=g) hF.injOn).symm
    _ ≤ ∑ p∈U ×ˢ V,g p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨hU n,hV n⟩
      · intro p _ _
        dsimp [g,c]
        positivity
    _ = (∑ n∈U,c n)*(∑ m∈V,1/(m:ℝ)^2) := by rw [Finset.sum_product,Finset.sum_mul]; simp [g,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hL V (fun n hn => (Finset.mem_Icc.mp hn).1))
        (Finset.sum_nonneg (fun n _ => by dsimp [c]; positivity))

#print axioms euler_log_rough_tail_square
end KiwiLean.P3a
