import KiwiLean.P5d.RawHaar

/-! Reconstruction uses at most one observation from each level.
An error of R in every scalar Haar observation therefore costs
at most (m+1)R at every time, including the final endpoint. -/
namespace KiwiLean.P5d.Hybrid
open Finset KiwiLean.P5d.Haar
noncomputable section

variable {d m : ℕ}

theorem position_local (i : Idx m) (w v : Row m (VectorD d))
    (h : ∀ j ∈ support i, w j = v j) :
    position w i.val = position v i.val ∧
    position w (i.val+1) = position v (i.val+1) := by
  induction m with
  | zero =>
    have he : w = v := funext (fun j ↦ h j (by simp [support]))
    exact he ▸ ⟨rfl,rfl⟩
  | succ m ih =>
    let j := parent i
    have hh : w (odd j) = v (odd j) := h _ (by rw [support]; exact mem_insert_self _ _)
    have hl (k : Idx m) (hk : k ∈ support j) : w (even k) = v (even k) := by
      apply h
      rw [support]
      exact mem_insert_of_mem (mem_image_of_mem even hk)
    obtain ⟨h₁,h₂⟩ := ih j (fun k ↦ w (even k)) (fun k ↦ v (even k)) hl
    have hp : position w (2*j.val) = position v (2*j.val) := by
      rw [position_even w j.isLt.le,position_even v j.isLt.le,h₁]
    have ho : position w (2*j.val+1) = position v (2*j.val+1) := by
      rw [position_odd w j,position_odd v j,h₁,h₂,hh]
    rcases (show i = even j ∨ i = odd j from parity i) with h'|h'
    · rw [h']
      exact ⟨hp,ho⟩
    · rw [h']
      refine ⟨ho,?_⟩
      change position w (2*j.val+1+1) = position v (2*j.val+1+1)
      rw [show 2*j.val+1+1 = 2*(j.val+1) by omega,
        position_even w (show j.val+1 ≤ 2^m from j.isLt),
        position_even v (show j.val+1 ≤ 2^m from j.isLt),h₂]

private theorem half_error {a b c u v w M R : ℝ} (hr : 0 ≤ R)
    (h₁ : |a-u| ≤ M) (h₂ : |b-v| ≤ M) (h₃ : |c-w| ≤ R) :
    |1/2*(a+b+c)-1/2*(u+v+w)| ≤ M+R := by
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem position_error {R : ℝ} (hr : 0 ≤ R) (w v : Row m (VectorD d))
    (h : ∀ j r, |w j r - v j r| ≤ R) {i : ℕ} (hi : i ≤ 2^m) (r : Fin d) :
    |position w i r - position v i r| ≤ ((m:ℝ)+1)*R := by
  induction m generalizing i with
  | zero =>
    have h₀ : i = 0 ∨ i = 1 := by rw [pow_zero] at hi; omega
    rcases h₀ with rfl|rfl
    · simp [position,walk,hr]
    · have h₁ : (0:ℕ) < 2^0 := by decide
      rw [position_succ w h₁,position_succ v h₁]
      simpa [position,walk,reconstruct] using h ⟨0,h₁⟩ r
  | succ m ih =>
    let a := fun j : Idx m ↦ w (even j)
    let b := fun j : Idx m ↦ v (even j)
    have hh {k : ℕ} (hk : k ≤ 2^m) :
        |position a k r - position b k r| ≤ ((m:ℝ)+1)*R :=
      ih a b (fun j ↦ h (even j)) hk
    rw [level_succ] at hi
    let j := i/2
    have hj : j ≤ 2^m := by unfold j; omega
    have he : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
    rw [Nat.cast_succ,add_mul _ (1:ℝ) R,one_mul]
    rcases he with he|he
    · rw [he,position_even w hj,position_even v hj]
      exact (hh hj).trans (le_add_of_nonneg_right hr)
    · have hj' : j < 2^m := by omega
      let z : Idx m := ⟨j,hj'⟩
      rw [he]
      change |position w (2*z.val+1) r - position v (2*z.val+1) r| ≤ _
      rw [position_odd w z,position_odd v z]
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
      exact half_error hr (hh hj) (hh (show j+1 ≤ 2^m from hj')) (h (odd z) r)

#print axioms position_local
#print axioms position_error
end
end KiwiLean.P5d.Hybrid
