module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedNormalChart
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedCellMin
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem generic_tilt (s : Finset V) (hs : 0 ∉ s) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ v∈s, L v≠0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert x s hx ih =>
    obtain ⟨L,hL⟩ := ih (fun hb => hs (Finset.mem_insert_of_mem hb))
    by_cases h : L x=0
    · have hnx : x≠0 := fun e => hs (e ▸ Finset.mem_insert_self _ _)
      obtain ⟨M,hM⟩ := Module.Projective.exists_dual_ne_zero ℝ hnx
      let F := (insert x s).image (fun v => -L v/M v)
      obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset F
      refine ⟨L+r•M,?_⟩
      intro v hv hzero
      change L v + r*M v=0 at hzero
      by_cases H : M v=0
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hM H
        · exact hL _ hv' (by simpa [H] using hzero)
      · have R : r=-L v/M v := (eq_div_iff H).mpr (by linarith)
        exact hr (Finset.mem_image.mpr ⟨v,hv,R.symm⟩)
    · exact ⟨L,fun v hv => (Finset.mem_insert.mp hv).elim (fun E => E ▸ h) (hL v)⟩

def lexPositive (a t : ℝ) : Prop := 0 < a ∨ (a=0 ∧ 0 < t)

theorem eventually_tilt_sign (a t : ℝ) (ht : t≠0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε →
      ((0 < a+e*t ↔ lexPositive a t) ∧ a+e*t≠0) := by
  by_cases ha : a=0
  · refine ⟨1,zero_lt_one,?_⟩
    intro e he _
    subst a
    simp [lexPositive,he,ht,ne_of_gt he]
  · let δ := |a|/(|t|+1)
    have hδ : 0 < δ := div_pos (abs_pos.mpr ha) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro e he heδ
    have H := (lt_div_iff₀ (show 0 < |t|+1 by positivity)).mp heδ
    have HH : |e*t| < |a| := by
      rw [abs_mul,abs_of_pos he]
      linarith
    have U := abs_lt.mp HH
    rcases lt_or_gt_of_ne ha with H | H
    · rw [abs_of_neg H] at U
      have N : a+e*t < 0 := by linarith
      simp [lexPositive,ha,H.not_gt,N.not_gt,ne_of_lt N]
    · rw [abs_of_pos H] at U
      have N : 0 < a+e*t := by linarith
      simp [lexPositive,H,N,ne_of_gt N]

theorem uniform_tilt_sign {J : Type*} (s : Finset J) (a t : J → ℝ)
    (ht : ∀ j∈s, t j≠0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε → ∀ j∈s,
      ((0 < a j+e*t j ↔ lexPositive (a j) (t j)) ∧ a j+e*t j≠0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | insert j s hj ih =>
    obtain ⟨d,hd,hD⟩ := eventually_tilt_sign (a j) (t j) (ht j (Finset.mem_insert_self _ _))
    obtain ⟨f,hf,hF⟩ := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    refine ⟨min d f,lt_min hd hf,fun e he hE i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hD e he (hE.trans_le (min_le_left _ _))
    · exact hF e he (hE.trans_le (min_le_right _ _)) i hi'

#print axioms generic_tilt
#print axioms uniform_tilt_sign
end KiwiLean.Speyer.Structure.Cells
