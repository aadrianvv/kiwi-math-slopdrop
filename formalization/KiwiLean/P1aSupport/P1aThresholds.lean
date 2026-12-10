module

public import KiwiLean.P1aSupport.P1aSlack

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

theorem cut_sum_minus_one {ι : Type*} [Fintype ι] (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) :
    (∑ i, (x i-1))+Fintype.card ι = ∑ i, x i := by
  classical
  calc
    _ = ∑ i, ((x i-1)+1) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (by have := hx i; omega))

/-- The arithmetic threshold lemma for prime-group colorful
partitions. It holds for all integer p>1, and its slack inequality
holds for every subset with fewer than r light colors. -/
theorem light_color_thresholds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (hp : 1 < p) (stock : ι → ℕ)
    (hc0 : ∀ i, 0 < stock i) (hcap : ∀ i, stock i < p)
    (hFeasible : p*r ≤ ∑ i, stock i) :
    ∃ cuts : ι → ℕ, (∀ i, 0 < cuts i ∧ cuts i ≤ stock i) ∧
      (∑ i, (cuts i-1)) ≤ r*(p-1) ∧
      ∀ I : Finset ι, I.card < r →
        (p:ℝ)*(∑ i ∈ I, excess (stock i) (cuts i)) ≤
          (∑ i, (stock i:ℝ)) - (p:ℝ)*(r:ℝ) := by
  let T := r*(p-1)+Fintype.card ι
  by_cases h : (∑ i, stock i) ≤ T
  · have H := cut_sum_minus_one stock hc0
    refine ⟨stock,fun i => ⟨hc0 i,le_rfl⟩,by dsimp [T] at h; omega,?_⟩
    intro I _
    have He (i : ι) : excess (stock i) (stock i) = 0 := by
      unfold excess
      rw [div_self (by exact_mod_cast (hc0 i).ne'),sub_self]
    have HF : (p:ℝ)*(r:ℝ) ≤ ∑ i, (stock i:ℝ) := by
      exact_mod_cast hFeasible
    simp only [He,Finset.sum_const_zero,mul_zero,sub_nonneg]
    exact HF
  · let D := (∑ i, stock i)-T
    have HD : 0 < D := Nat.sub_pos_of_lt (by omega)
    have hS : ∑ i, stock i = T+D := by dsimp [D]; omega
    obtain ⟨cuts,t,hs,hT,_,ht⟩ :=
      descend_to_target hp stock hcap (show Fintype.card ι ≤ T by dsimp [T]; omega)
        D stock 0 (initial_state stock hc0) hS
    have H := cut_sum_minus_one cuts hs.positive
    refine ⟨cuts,fun i => ⟨hs.positive i,hs.bounded i⟩,by dsimp [T] at hT; omega,?_⟩
    exact slack_at_stopping_sum hp stock cuts hcap hs (ht HD) hT

#print axioms light_color_thresholds
end KiwiLean.P1a
