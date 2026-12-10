module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

noncomputable def excess (c x : ℕ) : ℝ := (c:ℝ)/(x:ℝ)-1

theorem excess_nonneg {c x : ℕ} (h : 0 < x) (hcx : x ≤ c) :
    0 ≤ excess c x := by
  unfold excess
  exact sub_nonneg.mpr ((le_div_iff₀ (by exact_mod_cast h)).mpr (by exact_mod_cast (show 1*x ≤ c by simpa)))

theorem excess_decreases_with_denominator {c x y : ℕ} (h : 0 < x) (hxy : x ≤ y) :
    excess c y ≤ excess c x := by
  unfold excess
  exact sub_le_sub_right (div_le_div_of_nonneg_left (Nat.cast_nonneg c)
    (by exact_mod_cast h) (by exact_mod_cast hxy)) _

structure CutState {ι : Type*} (stock cuts : ι → ℕ) (t : ℝ) : Prop where
  positive : ∀ i, 0 < cuts i
  bounded : ∀ i, cuts i ≤ stock i
  below : ∀ i, excess (stock i) (cuts i) ≤ t
  above : ∀ i, 1 < cuts i → t ≤ excess (stock i) (cuts i-1)

theorem initial_state {ι : Type*} (stock : ι → ℕ) (hp : ∀ i, 0 < stock i) :
    CutState stock stock 0 := by
  refine ⟨hp,fun _ => le_rfl,?_,?_⟩
  · intro i
    unfold excess
    rw [div_self (by exact_mod_cast (hp i).ne'),sub_self]
  · intro i hi
    exact excess_nonneg (by omega) (by omega)

theorem next_rate_lower {p c x : ℕ} (hp : 1 < p) (hc : c < p) (hxc : x ≤ c)
    (hx : 1 < x) : 1/((p:ℝ)-1) ≤ excess c (x-1) := by
  have H : (0:ℝ) < ((x-1:ℕ):ℝ) := by exact_mod_cast (show 0 < x-1 by omega)
  have Hp : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  unfold excess
  have hSub : ((x-1:ℕ):ℝ) = (x:ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (by omega : 1 ≤ x) : ((x-1:ℕ):ℝ) = (x:ℝ)-(1:ℕ))
  rw [hSub] at H ⊢
  have hc' : (c:ℝ)<p := by exact_mod_cast hc
  have hxc' : (x:ℝ)≤c := by exact_mod_cast hxc
  have K : 1/((p:ℝ)-1) ≤ 1/((x:ℝ)-1) := one_div_le_one_div_of_le H (by linarith)
  apply K.trans
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ H).mpr
  field_simp [H.ne']
  linarith

theorem decrement_min_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 < p) (stock cuts : ι → ℕ) (t : ℝ)
    (hc : ∀ i, stock i < p) (hs : CutState stock cuts t)
    (hActive : ∃ i, 1 < cuts i) :
    ∃ (next : ι → ℕ) (u : ℝ),
      CutState stock next u ∧ (∑ i, next i)+1 = ∑ i, cuts i ∧
        t ≤ u ∧ 1/((p:ℝ)-1) ≤ u := by
  classical
  let S := Finset.univ.filter (fun i => 1 < cuts i)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hActive
    exact ⟨i,by simp [S,hi]⟩
  obtain ⟨i,hi,hMin⟩ := Finset.exists_min_image S (fun j => excess (stock j) (cuts j-1)) hS
  have hiX : 1 < cuts i := (Finset.mem_filter.mp hi).2
  let next := Function.update cuts i (cuts i-1)
  let u := excess (stock i) (cuts i-1)
  have hu : t ≤ u := hs.above i hiX
  have hN : next i = cuts i-1 := Function.update_self _ _ _
  have hOther (j : ι) (h : j ≠ i) : next j = cuts j := Function.update_of_ne h _ _
  have hSum : (∑ j, next j)+1 = ∑ j, cuts j := by
    rw [← Finset.sum_erase_add _ next (Finset.mem_univ i),← Finset.sum_erase_add _ cuts
      (Finset.mem_univ i),hN]
    have H : ∑ j ∈ Finset.univ.erase i, next j = ∑ j ∈ Finset.univ.erase i, cuts j := by
      exact Finset.sum_congr rfl (fun j hj => hOther j (Finset.mem_erase.mp hj).1)
    rw [H]
    omega
  refine ⟨next,u,⟨?_,?_,?_,?_⟩,hSum,hu,next_rate_lower hp (hc i) (hs.bounded i) hiX⟩
  · intro j
    by_cases hj : j=i
    · subst j; rw [hN]; omega
    · rw [hOther _ hj]; exact hs.positive j
  · intro j
    by_cases hj : j=i
    · subst j; rw [hN]; exact (Nat.sub_le _ _).trans (hs.bounded i)
    · rw [hOther _ hj]; exact hs.bounded j
  · intro j
    by_cases hj : j=i
    · subst j; rw [hN]
    · rw [hOther _ hj]; exact (hs.below j).trans hu
  · intro j hj
    by_cases hj' : j=i
    · subst j; rw [hN] at hj ⊢
      exact excess_decreases_with_denominator (by omega : 0 < cuts i-1-1) (by omega)
    · have hJ : 1 < cuts j := by simpa only [hOther j hj'] using hj
      rw [hOther j hj']
      exact hMin j (by simp [S,hJ])

theorem descend_to_target {ι : Type*} [Fintype ι] [DecidableEq ι] {p T : ℕ}
    (hp : 1 < p) (stock : ι → ℕ) (hc : ∀ i, stock i < p)
    (hT : Fintype.card ι ≤ T) (D : ℕ)
    (cuts : ι → ℕ) (t : ℝ) (hs : CutState stock cuts t)
    (hSum : ∑ i, cuts i = T+D) :
    ∃ (final : ι → ℕ) (u : ℝ),
      CutState stock final u ∧ (∑ i, final i)=T ∧ t≤u ∧
      (0 < D → 1/((p:ℝ)-1) ≤ u) := by
  induction D generalizing cuts t with
  | zero => exact ⟨cuts,t,hs,by simpa using hSum,le_rfl,by omega⟩
  | succ D ih =>
    have H : ∃ i, 1 < cuts i := by
      by_contra hh
      push Not at hh
      have HE : (∑ i, cuts i) = Fintype.card ι := by
        have h1 (i) : cuts i = 1 := by have H := hs.positive i; have := hh i; omega
        simp [h1]
      omega
    obtain ⟨next,v,hN,hSumN,hMon,hV⟩ := decrement_min_step hp stock cuts t hc hs H
    obtain ⟨final,u,hF,hUF,hVU,_⟩ := ih next v hN (by omega)
    exact ⟨final,u,hF,hUF,hMon.trans hVU,fun _ => hV.trans hVU⟩

#print axioms descend_to_target
#print axioms decrement_min_step
end KiwiLean.P1a
