module

public import KiwiLean.S0270.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

namespace KiwiLean.S0270

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma hitOutside_eq_traceKernel_of_summable {P : V → V → ℝ} {W : Finset V} {x y : V}
    (hsum : ∀ u z, Summable fun n ↦ avoid P W n u z * P z y)
    (hx : x ∉ W) (hy : y ∈ W) :
    hitOutside P W x y = traceKernel P W x y := by
  classical
  rw [traceKernel_eq_of_mem hy]
  unfold hitOutside
  have hsplit (z : V) :
      (∑' n : ℕ, avoid P W n x z * P z y) =
        (if x = z then 1 else 0) * P z y +
          ∑' n : ℕ, avoid P W (n + 1) x z * P z y := by
    simpa [avoid_zero] using (hsum x z).tsum_eq_zero_add
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hzero : (∑ z : V, (if x = z then 1 else 0) * P z y) = P x y := by simp
  rw [hzero]
  congr 1
  calc
    (∑ z : V, ∑' n : ℕ, avoid P W (n + 1) x z * P z y) =
        ∑ z : V, ∑' n : ℕ, ∑ u : V, killed P W x u * (avoid P W n u z * P z y) := by
      apply Finset.sum_congr rfl
      intro z _
      apply tsum_congr
      intro n
      rw [avoid_succ_start, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ z : V, ∑ u : V, ∑' n : ℕ, killed P W x u * (avoid P W n u z * P z y) := by
      apply Finset.sum_congr rfl
      intro z _
      exact Summable.tsum_finsetSum (s := Finset.univ)
        (f := fun u n ↦ killed P W x u * (avoid P W n u z * P z y))
        (fun u _ ↦ (hsum u z).mul_left _)
    _ = ∑ z : V, ∑ u : V, killed P W x u * (∑' n : ℕ, avoid P W n u z * P z y) := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      rw [tsum_mul_left]
    _ = ∑ u : V, ∑ z : V, killed P W x u * (∑' n : ℕ, avoid P W n u z * P z y) :=
      Finset.sum_comm
    _ = ∑ u : V, killed P W x u * hitOutside P W u y := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hitOutside, Finset.mul_sum]
    _ = ∑ u ∈ outside W, P x u * hitOutside P W u y := by
      simp [killed, hx, outside, Finset.sum_filter]

end

end KiwiLean.S0270
