import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem ordinary_lattice_convolution_injective {σ ι : Type*}
    [Fintype σ] [Fintype ι] [Nonempty ι]
    (w : ι→σ→ℕ) (f : (σ→ℕ)→ℝ)
    (h : ∀ a, (∑ i, if w i≤a then f (a-w i) else 0)=0) :
    ∀ a,f a=0 := by
  classical
  let v (i : ι) := Finsupp.equivFunOnFinite.symm (w i)
  let W : MvPowerSeries σ ℝ := ∑ i,monomial (v i) 1
  let F : MvPowerSeries σ ℝ := fun a => f ⇑a
  have hw : W≠0 := by
    intro he
    let i : ι := Classical.choice inferInstance
    have H := congrArg (coeff (v i)) he
    rw [map_zero] at H
    simp only [W,map_sum,coeff_monomial] at H
    have hp : (0:ℝ)<∑ j, if v i=v j then (1:ℝ) else 0 := by
      exact Finset.sum_pos' (fun j _ => by positivity) ⟨i,Finset.mem_univ _,by simp⟩
    exact hp.ne' H
  have hs : W*F=0 := by
    ext a
    simp only [W,Finset.sum_mul,map_sum,coeff_monomial_mul,one_mul,map_zero]
    refine Eq.trans ?_ (h (⇑a))
    apply Finset.sum_congr rfl
    intro i _
    have hv : (⇑(v i))=w i := Finsupp.equivFunOnFinite.apply_symm_apply _
    have he : v i≤a ↔ w i≤(⇑a) := by
      rw [←hv]
      rfl
    have hd : (⇑(a-v i))=(⇑a)-w i := by
      rw [←hv]
      rfl
    by_cases H : v i≤a
    · rw [ite_eq_left H,ite_eq_left (he.mp H)]
      change f (⇑(a-v i))=_
      rw [hd]
    · rw [ite_eq_right H,ite_eq_right (fun k => H (he.mpr k))]
  have hf := (mul_eq_zero.mp hs).resolve_left hw
  intro a
  have hh := congrArg (coeff (Finsupp.equivFunOnFinite.symm a)) hf
  rw [map_zero] at hh
  change f (⇑(Finsupp.equivFunOnFinite.symm a))=0 at hh
  have hA : (⇑(Finsupp.equivFunOnFinite.symm a))=a := Finsupp.equivFunOnFinite.apply_symm_apply a
  rw [hA] at hh
  exact hh

def extendZeroOutside {σ : Type*} (T : Finset σ) [DecidablePred (·∈T)] (x : T→ℕ) : σ→ℕ :=
  fun i => if h : i∈T then x ⟨i,h⟩ else 0

theorem extendZeroOutside_sub {σ : Type*} [DecidableEq σ] (T : Finset σ)
    (x : T→ℕ) (a : σ→ℕ) :
    extendZeroOutside T x-a = extendZeroOutside T (x-fun i : T => a i) := by
  funext i
  simp only [Pi.sub_apply,extendZeroOutside]
  split <;> simp only [zero_tsub]

theorem clipped_lattice_convolution_injective {σ ι : Type*}
    [Fintype σ] [Fintype ι] [Nonempty ι]
    (w : ι→σ→ℕ) (f : (σ→ℕ)→ℝ)
    (h : ∀ a, (∑ i,f (a-w i))=0) :
    ∀ a,f a=0 := by
  classical
  have main (n : ℕ) : ∀ (T : Finset σ), T.card = n →
      ∀ y : T → ℕ, f (extendZeroOutside T y) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hT
      have zeroBoundary (y : T → ℕ) (j : T) (hj : y j = 0) :
          f (extendZeroOutside T y) = 0 := by
        let z := extendZeroOutside T y
        let U := T.filter (fun i => 0 < z i)
        have hU : U ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun hU => ?_⟩
          have jU : j.val ∈ U := hU.symm ▸ j.property
          have hp := (Finset.mem_filter.mp jU).2
          simp [z,extendZeroOutside,j.property,hj] at hp
        have hcard : U.card < n := (Finset.card_lt_card hU).trans_le hT.le
        let yU : U → ℕ := fun i => z i
        have he : extendZeroOutside U yU = z := by
          funext i
          by_cases h : i ∈ U
          · simp [extendZeroOutside,yU,h]
          · have hz : z i = 0 := by
              by_cases hi : i ∈ T
              · exact Nat.eq_zero_of_not_pos (fun hp => h (Finset.mem_filter.mpr ⟨hi,hp⟩))
              · simp [z,extendZeroOutside,hi]
            simp [extendZeroOutside,h,hz]
        rw [←show z = extendZeroOutside T y from rfl,←he]
        exact ih _ hcard U rfl yU
      let g (x : T → ℕ) := f (extendZeroOutside T (x+1))
      let w' (i : ι) : T → ℕ := fun j => w i j
      have hg : ∀ a, (∑ i, if w' i ≤ a then g (a - w' i) else 0) = 0 := by
        intro a
        have H := h (extendZeroOutside T (a+1))
        simp_rw [extendZeroOutside_sub] at H
        refine (Finset.sum_congr rfl fun i _ => ?_).trans H
        by_cases hi : w' i ≤ a
        · rw [ite_eq_left hi]
          unfold g
          congr 2
          funext j
          have hh : w' i j ≤ a j := hi j
          change a j - w' i j + 1 = a j + 1 - w' i j
          omega
        · rw [ite_eq_right hi]
          change ¬ ∀ j, w' i j ≤ a j at hi
          push Not at hi
          obtain ⟨j,hj⟩ := hi
          symm
          apply zeroBoundary _ j
          change a j + 1 - w' i j = 0
          omega
      intro y
      by_cases hy : ∀ i, 0 < y i
      · have hy' : (y-1)+1 = y := by
          funext i
          change y i - 1 + 1 = y i
          have hh := hy i
          omega
        simpa [g,hy'] using ordinary_lattice_convolution_injective w' g hg (y-1)
      · push Not at hy
        obtain ⟨j,hj⟩ := hy
        exact zeroBoundary y j (by omega)
  intro x
  have H := main (Finset.univ : Finset σ).card Finset.univ rfl (fun i => x i.val)
  have he : extendZeroOutside (Finset.univ : Finset σ) (fun i => x i.val) = x := by
    funext j
    simp [extendZeroOutside]
  rwa [he] at H

#print axioms clipped_lattice_convolution_injective
end KiwiLean.P3a
