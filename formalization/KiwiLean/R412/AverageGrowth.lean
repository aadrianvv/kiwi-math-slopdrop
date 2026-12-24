import KiwiLean.R412.SpanningList

/-!
# R412: discrete sparse-layer selection

The unweighted specialization of the low-stretch argument of Elkin,
Emek, Spielman and Teng (arXiv:cs/0411064, §§3–4) needs only integer
growth estimates. Use blocks of d consecutive radii. If no radius
has small boundary relative to its volume, then volume plus one
doubles after each block, even if the initial volume vanishes.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Stretch.Cone

variable {k d : ℕ} {u b : ℕ → ℕ}

private lemma block_growth (hd : 0 < d) (hu : ∀ i, u i + b i ≤ u (i+1))
    (hf : ∀ i < k*d, u i < d * b i) {j : ℕ} (hj : j < k) :
    2 * (u (j*d) + 1) ≤ u ((j+1)*d) + 1 := by
  let t := j*d
  have hm : Monotone u := monotone_nat_of_le_succ (fun i => (Nat.le_add_right _ _).trans (hu i))
  have he (r : ℕ) (hr : r ≤ d) :
      d*u t + r*(u t+1) ≤ d*u (t+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hj' : t+r < k*d := by
        have h := Nat.mul_le_mul_right d hj
        rw [Nat.succ_mul] at h
        unfold t
        omega
      have hh : u t + 1 ≤ d * b (t+r) := (hm (Nat.le_add_right _ _)).trans_lt (hf _ hj')
      rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc t r 1]
      exact (Nat.add_le_add (ih (by omega)) hh).trans (by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left d (hu _))
  have hh : u t + (u t+1) ≤ u (t+d) := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add d (u t)]; exact he d le_rfl) hd
  rw [Nat.add_mul,Nat.one_mul]
  change 2 * (u t + 1) ≤ u (t+d) + 1
  omega

theorem sparse_layer (hd : 0 < d) (hu : ∀ i, u i + b i ≤ u (i+1))
    (hk : u (k*d) + 1 < 2^k) : ∃ i < k*d, d*b i ≤ u i := by
  by_contra! h
  have he (j : ℕ) (hj : j ≤ k) : 2^j ≤ u (j*d)+1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (block_growth hd hu h hj)
  exact hk.not_ge (he k le_rfl)

#print axioms sparse_layer
end KiwiLean.R412.Stretch.Cone
