import KiwiLean.R404.TriangularDyadicDecomposition
import KiwiLean.R404.DyadicTailBound

/-! # Exact shell summation for whole-plane lattice masses -/

noncomputable section
set_option autoImplicit false

open Finset
namespace KiwiLean.R404.Triangular

def reversedShellDiff (p : Set.Icc (0:ℝ) 1) (N j n k : ℕ) : ℝ :=
  if k=0 then 0 else diff j (shellMass p ((2:ℝ)^N * (1/2:ℝ)^k)) n

theorem dyadic_radius_reverse (N k : ℕ) (hk : k ≤ N) :
    (2:ℝ)^N * (1/2:ℝ)^k = (2:ℝ)^(N-k) := by
  rw [pow_sub₀ _ (by norm_num) hk,one_div,inv_pow]

theorem diff_fullVolumeMass_eq_reversed_shells (p : Set.Icc (0:ℝ) 1)
    (N j : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    diff j (fullVolumeMass p) n =
      (∑ k ∈ range (N+1), reversedShellDiff p N j n k) +
        diff j (lastShellMass p ((2:ℝ)^N)) n := by
  rw [diff_fullVolumeMass_eq_dyadic p N j hn, sum_range_succ']
  simp only [reversedShellDiff,Nat.succ_ne_zero,ite_false,ite_true,add_zero]
  congr 1
  rw [← sum_range_reflect (fun k => diff j (shellMass p ((2:ℝ)^k)) n) N]
  refine sum_congr rfl fun k hk => ?_
  have h : k+1 ≤ N := Nat.succ_le_of_lt (mem_range.mp hk)
  rw [dyadic_radius_reverse N (k+1) h,show N-1-k = N-(k+1) by omega]

/-- Compact-volume-window bound (10) with actual full cluster-size atoms.
The Fourier bounds on small shells and on the terminal shell are explicit. -/
theorem fullVolumeDiff_compact_window
    (p : Set.Icc (0:ℝ) 1) (N j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {δ D C Ctop : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hvol : δ * ((2:ℝ)^N)^volumeExponent ≤ (n:ℝ))
    (hgap : 0 < volumeExponent*D-(armExponent+volumeExponent*(1+j)))
    (small : ∀ k < N,
      |diff j (shellMass p ((2:ℝ)^k)) n| ≤
        C * ((2:ℝ)^k)^(-(armExponent+volumeExponent*(1+j))) *
          min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D))
    (last : |diff j (lastShellMass p ((2:ℝ)^N)) n| ≤
      Ctop * ((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+j)))) :
    |diff j (fullVolumeMass p) n| ≤
      (C/δ^D * (1-(1/2:ℝ)^(volumeExponent*D-(armExponent+volumeExponent*(1+j))))⁻¹ + Ctop) *
        ((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+j))) := by
  refine eq10_of_eq9 j (N+1) (by positivity) hδ hvol hD hgap hC
    (reversedShellDiff p N j n) _ _ (diff_fullVolumeMass_eq_reversed_shells p N j hn) ?_ last
  intro k hk
  have hle : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases he : k=0
  · rw [reversedShellDiff,ite_eq_left he,abs_zero]
    positivity
  · dsimp only
    rw [reversedShellDiff,ite_eq_right he,dyadic_radius_reverse N k hle]
    exact small (N-k) (by omega)

/-- Outside the size window: every named finite- and terminal-shell envelope
gives the claimed power bound on actual full-volume atoms. -/
theorem fullVolumeDiff_outer_power
    (p : Set.Icc (0:ℝ) 1) (N j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {D C Ctop σ H : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hCtop : 0 ≤ Ctop)
    (hσ : 0 < σ) (hH : 0 ≤ H)
    (hvol : ((2:ℝ)^N)^volumeExponent ≤ (n:ℝ))
    (hgap : 0 < volumeExponent*D-(armExponent+volumeExponent*(1+j)))
    (hexp : (armExponent/volumeExponent + (1+j)) + σ*H ≤ D)
    (small : ∀ k < N,
      |diff j (shellMass p ((2:ℝ)^k)) n| ≤
        C * ((2:ℝ)^k)^(-(armExponent+volumeExponent*(1+j))) *
          min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D))
    (last : |diff j (lastShellMass p ((2:ℝ)^N)) n| ≤
      Ctop * ((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+j))) *
        min 1 ((((2:ℝ)^N)^volumeExponent/(n:ℝ))^D)) :
    (n:ℝ)^(armExponent/volumeExponent+(1+j)) * |diff j (fullVolumeMass p) n| ≤
      (2:ℝ)^H * (C * (1-(1/2:ℝ)^(volumeExponent*D-(armExponent+volumeExponent*(1+j))))⁻¹+Ctop) *
        (1+((n:ℝ)/((2:ℝ)^N)^volumeExponent)^σ)^(-H) := by
  let R : ℝ := (2:ℝ)^N
  let η : ℝ := armExponent/volumeExponent+(1+j)
  let A : ℝ := C*(1-(1/2:ℝ)^(volumeExponent*D-(armExponent+volumeExponent*(1+j))))⁻¹+Ctop
  have hR : 0 < R := by dsimp [R]; positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 ≤ A := by
    have H₀ := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hgap
    dsimp [A]
    have i : 0 ≤ (1-(1/2:ℝ)^(volumeExponent*D-(armExponent+volumeExponent*(1+j))))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr H₀.le)
    exact add_nonneg (mul_nonneg hC i) hCtop
  have hh : volumeExponent*η = armExponent+volumeExponent*(1+j) := by
    dsimp [η]
    rw [mul_add,mul_div_cancel₀ _ (by norm_num [volumeExponent])]
  apply weighted_tail_of_scale hR hn0 hvol hH hσ hA hexp
  rw [hh]
  refine dyadic_tail_of_terminal_envelope j (N+1) hR hn0 hD hgap hC hCtop
    (reversedShellDiff p N j n) _ _ (diff_fullVolumeMass_eq_reversed_shells p N j hn) ?_ last
  intro k hk
  have hle : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases he : k=0
  · rw [reversedShellDiff,ite_eq_left he,abs_zero]
    positivity
  · dsimp [R]
    rw [reversedShellDiff,ite_eq_right he,dyadic_radius_reverse N k hle]
    exact small (N-k) (by omega)

#print axioms fullVolumeDiff_compact_window
#print axioms fullVolumeDiff_outer_power

end KiwiLean.R404.Triangular
