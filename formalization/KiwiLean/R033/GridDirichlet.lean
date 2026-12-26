import KiwiLean.R033.GridOrdering
import KiwiLean.R033.JumpMonotone

/-! Maximum principles for the killed jump kernel. The reflection
comparison pairs each site with its mirror before estimating the sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ} {h : ℝ}

theorem jump_pos (hp : 0 < h) (i j : Fin n) : 0 < jumpMatrix n h i j :=
  jumpWeight_pos hp _

theorem jump_rev (h : ℝ) (i j : Fin n) : jumpMatrix n h i.rev j.rev = jumpMatrix n h i j := by
  simp only [jumpMatrix,of_apply,Nat.dist,Fin.val_rev]
  congr 1
  omega

theorem jump_left (hp : 0 < h) {i j : Fin n} (il : i ≤ i.rev) (jl : j ≤ j.rev) :
    jumpMatrix n h i j.rev ≤ jumpMatrix n h i j := by
  apply jumpWeight_mono hp
  simp only [Nat.dist,Fin.val_rev,Fin.le_iff_val_le_val] at *
  omega

theorem jump_maximum (hp : 0 < h) (v : Fin n → ℝ) {a : ℝ} (an : 0 ≤ a)
    (test : ∀ i, a < v i → v i ≤ (jumpMatrix n h *ᵥ v) i) : ∀ i, v i ≤ a := by
  intro i
  by_contra! hi
  obtain ⟨j,_,mx⟩ := Finset.exists_max_image Finset.univ v ⟨i,Finset.mem_univ _⟩
  have p := hi.trans_le (mx i (Finset.mem_univ i))
  have b : (jumpMatrix n h *ᵥ v) j ≤ (∑ k, jumpMatrix n h j k) * v j := by
    rw [Finset.sum_mul]
    simp only [mulVec,dotProduct]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (mx k (Finset.mem_univ _)) (jump_pos hp j k).le
  exact (not_lt_of_ge ((test j p).trans b))
    (mul_lt_of_lt_one_left (an.trans_lt p) (jumpMatrix_row_lt n hp j))

theorem jump_isUnit (n : ℕ) (hp : 0 < h) : IsUnit (1 - jumpMatrix n h) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v u huv
  rw [sub_mulVec,sub_mulVec,one_mulVec,one_mulVec] at huv
  have comp (x y : Fin n → ℝ)
      (e : x - jumpMatrix n h *ᵥ x = y - jumpMatrix n h *ᵥ y) : ∀ i, x i ≤ y i := by
    have d : jumpMatrix n h *ᵥ (x-y) = x-y := by
      rw [mulVec_sub]
      ext i
      have g := congrFun e i
      simp only [Pi.sub_apply] at g ⊢
      linarith
    intro i
    exact sub_nonpos.mp (jump_maximum hp (x-y) le_rfl (fun k _ => (congrFun d.symm k).le) i)
  exact funext fun i => le_antisymm (comp _ _ huv i) (comp _ _ huv.symm i)

theorem jump_rev_mul (h : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (jumpMatrix n h *ᵥ (fun j => v j.rev)) i = (jumpMatrix n h *ᵥ v) i.rev := by
  simp only [mulVec,dotProduct]
  rw [←Equiv.sum_comp Fin.revPerm (fun j => jumpMatrix n h i.rev j * v j)]
  simp only [show (Fin.revPerm : Fin n → Fin n) = Fin.rev from rfl,jump_rev]

theorem jump_antisymmetric_maximum (hp : 0 < h) (v : Fin n → ℝ)
    (anti : ∀ i, v i.rev = -v i)
    (test : ∀ i, i ≤ i.rev → 0 < v i → v i ≤ (jumpMatrix n h *ᵥ v) i) :
    ∀ i, i ≤ i.rev → v i ≤ 0 := by
  intro i il
  by_contra! hi
  let L := Finset.univ.filter (fun k : Fin n => k ≤ k.rev)
  have im : i ∈ L := by simp [L,il]
  obtain ⟨j,jm,mx⟩ := Finset.exists_max_image L v ⟨i,im⟩
  have jp := hi.trans_le (mx _ im)
  have jl := (Finset.mem_filter.mp jm).2
  let K := jumpMatrix n h j
  have left (k : Fin n) (kl : k ≤ k.rev) :
      K k * v k + K k.rev * v k.rev ≤ (K k + K k.rev) * v j := by
    rw [anti,mul_neg,←sub_eq_add_neg,←sub_mul]
    have e : K k - K k.rev ≤ K k + K k.rev := by linarith [show 0 < K k.rev from jump_pos hp _ _]
    exact (mul_le_mul_of_nonneg_left (mx k (by simp [L,kl]))
      (sub_nonneg.mpr (jump_left hp jl kl))).trans (mul_le_mul_of_nonneg_right e jp.le)
  have pair (k : Fin n) :
      K k * v k + K k.rev * v k.rev ≤ (K k + K k.rev) * v j := by
    rcases le_total k k.rev with l|l
    · exact left k l
    · simpa only [Fin.rev_rev,add_comm] using left k.rev (by simpa)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun k _ => pair k)
  have e (f : Fin n → ℝ) : ∑ k : Fin n, f k.rev = ∑ k, f k := Equiv.sum_comp Fin.revPerm f
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_add_distrib,
    e (fun k => K k * v k),e K] at b
  have t := test j jl jp
  change v j ≤ ∑ k, K k * v k at t
  have q : (∑ k, K k) * v j < v j := mul_lt_of_lt_one_left jp (jumpMatrix_row_lt n hp j)
  linarith

def gridHarmonic (h : ℝ) (v : Fin (n+2) → ℝ) : Prop :=
  ∀ i : Fin n, v (gridMiddle i) = (jumpMatrix (n+2) h *ᵥ v) (gridMiddle i)

theorem gridHarmonic.rev {v : Fin (n+2) → ℝ} (a : gridHarmonic h v) :
    gridHarmonic h (fun i => v i.rev) := by
  intro i
  simp only [jump_rev_mul,gridMiddle_rev]
  exact a i.rev

theorem gridHarmonic.bounds (hp : 0 < h) {v : Fin (n+2) → ℝ} (a : gridHarmonic h v)
    (first : v 0 = 1) (last : v (Fin.last (n+1)) = 0) :
    (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ 1) ∧ ∀ i, i ≤ i.rev → v i.rev ≤ v i := by
  refine ⟨?_,?_,?_⟩
  · have e : ∀ i, (-v) i ≤ 0 := by
      apply jump_maximum hp _ le_rfl
      intro i pi
      rcases gridMiddle_or_end i with rfl|rfl|⟨j,rfl⟩
      · norm_num [first] at pi
      · simp [last] at pi
      · rw [mulVec_neg,Pi.neg_apply,Pi.neg_apply,a]
    simpa using e
  · apply jump_maximum hp _ zero_le_one
    intro i pi
    rcases gridMiddle_or_end i with rfl|rfl|⟨j,rfl⟩
    · simp [first] at pi
    · norm_num [last] at pi
    · exact (a j).le
  · let d := (fun i => v i.rev) - v
    have anti : ∀ i, d i.rev = -d i := by simp [d,neg_sub]
    have test : ∀ i, i ≤ i.rev → 0 < d i → d i ≤ (jumpMatrix (n+2) h *ᵥ d) i := by
      intro i il pi
      rcases gridMiddle_or_end i with rfl|rfl|⟨j,rfl⟩
      · norm_num [d,first,last] at pi
      · simp at il
      · unfold d
        rw [mulVec_sub,Pi.sub_apply,Pi.sub_apply,←a.rev j,a j]
    exact fun i il => sub_nonpos.mp (jump_antisymmetric_maximum hp d anti test i il)

#print axioms gridHarmonic.bounds
end KiwiLean.R033
