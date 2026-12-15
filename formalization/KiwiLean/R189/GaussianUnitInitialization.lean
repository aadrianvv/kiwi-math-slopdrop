module

public import KiwiLean.R189.UnitPacking
public import KiwiLean.R189.GaussianPackingEnvelope
public import KiwiLean.R189.LatticeGaussianPoisson
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Actual Gaussian initialization by unit separated shell counting -/

namespace KiwiLean.R189.GaussianUnitInitialization

open MeasureTheory Module UnitPacking GaussianPackingEnvelope LatticeGaussianPoisson LatticeWindings
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem theta_initial_le_two (L : Submodule ℤ E) (n : ℕ) (hn : finrank ℝ E ≤ n)
    (minimum : ∀ x : L, x ≠ 0 → 1 ≤ ‖x.1‖) :
    theta L (1/((n:ℝ)+1)^2) 0 ≤ 2 := by
  classical
  let a : ℝ := Real.pi * ((n:ℝ)+1)^4
  have ap : 0 < a := by dsimp [a]; positivity
  have width : Real.pi / (1 / ((n:ℝ)+1)^2)^2 = a := by
    dsimp [a]
    field_simp
  simp only [theta, shiftedGaussianMass, width, sub_zero]
  let w (x : L) := Real.exp (-a * ‖x.1‖^2)
  change ∑' x : L, w x ≤ 2
  apply Real.tsum_le_of_sum_le (fun x => Real.exp_nonneg _)
  intro S
  let U : Finset L := (insert 0 S).erase 0
  let j (x : L) : ℕ := ⌊‖x.1‖⌋₊
  have jp (x : L) (hx : x ∈ U) : 0 < j x := by
    have nz := (Finset.mem_erase.mp hx).1
    exact (Nat.le_floor_iff (by positivity)).2 (by simpa using minimum x nz)
  have sum_tail : ∑ x ∈ U, w x ≤ 1 := by
    let T := U.image j
    have z (k : ℕ) (hk : k ∈ T) : 0 < k := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact jp x hx
    let B (k : ℕ) : Finset L := U.filter (fun x => j x = k)
    let em : L ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    have cardB (k : ℕ) : ((B k).card : ℝ) ≤ (2*(k:ℝ)+3)^n := by
      have h := card_le_of_unit_separated_finset ((B k).map em)
        (R := (k:ℝ)+1) (by positivity) ?_ ?_ (volume : Measure E)
      · simp only [Finset.card_map] at h
        exact h.trans (by
          rw [show 2*((k:ℝ)+1)+1 = 2*(k:ℝ)+3 by ring]
          exact pow_le_pow_right₀ (by linarith [show 0 ≤ (k:ℝ) from Nat.cast_nonneg k]) hn)
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
        have h := Nat.lt_floor_add_one ‖x.1‖
        change ‖x.1‖ < (j x:ℝ)+1 at h
        change ‖x.1‖ ≤ (k:ℝ)+1
        exact (by simpa only [(Finset.mem_filter.mp hx).2] using h.le)
      · intro x hx y hy ne
        obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
        rw [dist_eq_norm]
        exact minimum (u-v) (fun eq => ne (congrArg em (sub_eq_zero.mp eq)))
    have shell (k : ℕ) (hk : k ∈ T) : ∑ x ∈ B k, w x ≤ (1/2:ℝ)^k := by
      have monotone (x : L) (hx : x ∈ B k) : w x ≤ Real.exp (-a * (k:ℝ)^2) := by
        have lo : (k:ℝ) ≤ ‖x.1‖ := by
          have f := Nat.floor_le (norm_nonneg x.1)
          change (j x : ℝ) ≤ ‖x.1‖ at f
          simpa only [(Finset.mem_filter.mp hx).2] using f
        have sq := pow_le_pow_left₀ (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) lo 2
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left sq (by linarith : -a ≤ 0))
      calc
        _ ≤ ∑ _x ∈ B k, Real.exp (-a * (k:ℝ)^2) :=
          Finset.sum_le_sum fun x hx => monotone x hx
        _ = ((B k).card:ℝ) * Real.exp (-a * (k:ℝ)^2) := by simp
        _ ≤ (2*(k:ℝ)+3)^n * Real.exp (-a * (k:ℝ)^2) :=
          mul_le_mul_of_nonneg_right (cardB k) (Real.exp_nonneg _)
        _ ≤ _ := by
          convert weighted_shell_le_geometric (z k hk) n using 1
          dsimp [a]
          congr 2
          ring
    calc
      ∑ x ∈ U, w x = ∑ k ∈ T, ∑ x ∈ B k, w x :=
        (Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem j hx) w).symm
      _ ≤ ∑ k ∈ T, (1/2:ℝ)^k := Finset.sum_le_sum shell
      _ ≤ 1 := by
        have hS : Summable (fun k : ℕ => (1/2:ℝ)^(k+1)) := by
          exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).comp_injective Nat.succ_injective
        have total : ∑' k : ℕ, (1/2:ℝ)^(k+1) = 1 := by
          simp_rw [pow_succ]
          rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)]
          norm_num
        let J := T.image (fun k => k-1)
        have reindex : ∑ k ∈ J, (1/2:ℝ)^(k+1) = ∑ k ∈ T, (1/2:ℝ)^k := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have eq : k-1+1=k := by have := z k hk; omega
            simp only [eq]
          · intro k hk m hm eq
            have hk' := z k hk
            have hm' := z m hm
            change k-1=m-1 at eq
            omega
        rw [← reindex]
        exact (hS.sum_le_tsum J (fun _ _ => by positivity)).trans_eq total
  have enlarge : ∑ x ∈ S, w x ≤ ∑ x ∈ insert 0 S, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (fun x _ _ => Real.exp_nonneg _)
  have split : insert 0 U = insert 0 S := Finset.insert_erase (Finset.mem_insert_self 0 S)
  rw [← split, Finset.sum_insert (Finset.notMem_erase 0 _)] at enlarge
  have one : w 0 = 1 := by simp [w]
  rw [one] at enlarge
  linarith

end

end KiwiLean.R189.GaussianUnitInitialization
