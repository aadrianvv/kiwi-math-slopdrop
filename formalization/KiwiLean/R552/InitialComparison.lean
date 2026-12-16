import KiwiLean.R552.InitialWitness
import KiwiLean.R552.UniformInputs

/-!
# A degree-uniform initial comparison sufficient for the absolute theorem

For 12(k−1) ≤ qd, at order 2qd, the reference coefficients are maximal.
If k ≥ 4, equality forces a block union. This proof uses neither the
nondivisible-order interpolation nor the sharp initial cutoff.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
namespace Initial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q D : ℕ}

lemma block_size (q d : ℕ) : Fintype.card (BlockVertices q d) = 2*q*d := by
  simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  ring

theorem compare_test (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    (hd : 0 < D) {t : ℕ} (ht : 12*t ≤ q*(D+1)) {h : ℕ → ℝ} (hh : Good D h) :
    deletionStatistic G t (test D h) ≤ deletionStatistic (blockGraph q (D+1)) t (test D h) ∧
    (deletionStatistic G t (test D h) = deletionStatistic (blockGraph q (D+1)) t (test D h) →
      ∀ j < t, (j+1 < t ∨ ∀ r < D, h (r+1) < h r) → ¬ Witness G (D+1) j) := by
  induction t generalizing h with
  | zero =>
    rw [start G hr,start _ (blockGraph_regular q (D+1)),hn,block_size]
    exact ⟨le_rfl,fun _ j hj => by omega⟩
  | succ t ih =>
    obtain ⟨k,hk,hs,hstep⟩ := hh.advance hd (scale_large ht)
    obtain ⟨hu,he⟩ := ih (by omega) hk
    have hu' := step_identity G hr (hn.trans (Nat.mul_assoc _ _ _)) (by omega) hstep
    have hv := step_identity (blockGraph q (D+1)) (blockGraph_regular _ _)
      ((block_size _ _).trans (Nat.mul_assoc _ _ _)) (by omega) hstep
    rw [loss_block,add_zero] at hv
    have hm := loss_nonneg G t hh.anti
    refine ⟨by linarith only [hu,hu',hv,hm],?_⟩
    intro heq j hj hj' hw
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hj0|hj0
    · subst j
      have hh' := hj'.resolve_left (lt_irrefl _)
      have hl := hw _ hh.anti (by simpa using hh')
      linarith only [hu,hu',hv,heq,hl]
    · exact he (by linarith only [hu,hu',hv,hm,heq]) j hj0 (Or.inr hs) hw

theorem compare_count {d k : ℕ} (hn : Fintype.card V = 2*q*d)
    (hr : G.IsRegularOfDegree d) (hd : 2 ≤ d) (hk : 12*(k-1) ≤ q*d) :
    matchingCount G k ≤ matchingCount (blockGraph q d) k ∧
      (4 ≤ k → matchingCount G k = matchingCount (blockGraph q d) k → IsBlockUnion G q d) := by
  obtain ⟨D,rfl⟩ : ∃ D : ℕ, d = D+1 := ⟨d-1,by omega⟩
  cases k with
  | zero => simp
  | succ t =>
    rw [Nat.add_sub_cancel] at hk
    obtain ⟨hu,he⟩ := compare_test G hn hr (by omega) hk (good_one D)
    rw [test_one,deletionStatistic_degree,deletionStatistic_degree] at hu he
    constructor
    · exact_mod_cast le_of_mul_le_mul_left hu (by positivity)
    · intro hl heq
      by_contra hg
      obtain ⟨j,hj,hw⟩ := early_witness G (Nat.succ_pos D) hn hr hg
      exact he (by rw [heq]) j (by omega) (Or.inl (by omega)) hw

end Initial

theorem initial_range : InitialRange := by
  classical
  intro q d k G _ hd hr hk
  exact Initial.compare_count G (Initial.block_size q d) hr hd hk

#print axioms initial_range
end KiwiLean.R552
