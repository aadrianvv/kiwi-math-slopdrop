import KiwiLean.R404.ShellAverages

/-! R404 / K1613, §4. Recover the exact-mass factor from an exponential
radius tail on a capped *interval of masses* and a Fourier first
difference bound. The population mass may oscillate: no monotonicity,
continuum density or probability at an individual atom is presumed. -/
noncomputable section
open Finset
namespace KiwiLean.R404.Shape

theorem capped_atom_square {u : ℕ → ℝ} (pos : ∀ j, 0 ≤ u j)
    {G Y : ℝ} (g : 0 < G) (n M : ℕ)
    (grad : ∀ k < M, |u (n+k+1)-u (n+k)| ≤ G)
    (room : u n ≤ 2*G*M)
    (total : ∑ j ∈ Finset.range (M+1), u (n+j) ≤ Y) :
    (u n)^2 ≤ 4*G*Y := by
  let L := ⌊u n/(2*G)⌋₊
  have two : 0 < 2*G := by linarith
  have hroom : u n/(2*G) ≤ M := (div_le_iff₀ two).mpr (by linarith [room])
  have lm : L ≤ M := Nat.floor_le_of_le hroom
  have low : (L:ℝ) * (2*G) ≤ u n := (le_div_iff₀ two).mp (Nat.floor_le (div_nonneg (pos n) two.le))
  have up : u n ≤ ((L:ℝ)+1)*(2*G) := ((div_le_iff₀ two).mp
    (Nat.lt_floor_add_one (u n/(2*G))).le)
  have lips (j : ℕ) (hj : j ≤ L) : u n - j*G ≤ u (n+j) := by
    induction j with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have hd := (abs_le.mp (grad k (by omega))).1
      simp only [Nat.cast_succ, Nat.add_succ]
      linarith
  have localSum : (L+1:ℝ)*(u n/2) ≤ ∑ j ∈ Finset.range (L+1), u (n+j) := by
    calc
      _ = ∑ _j ∈ Finset.range (L+1), (u n/2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => by
        have jl : j ≤ L := by have := Finset.mem_range.mp hj; omega
        have realjl : (j:ℝ) ≤ L := by exact_mod_cast jl
        nlinarith [lips j jl, mul_le_mul_of_nonneg_right realjl g.le,low]
  have enlarge : ∑ j ∈ Finset.range (L+1), u (n+j) ≤ ∑ j ∈ Finset.range (M+1), u (n+j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => pos _)
  have h := localSum.trans (enlarge.trans total)
  have hu := mul_le_mul_of_nonneg_right up (pos n)
  have hg := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*G by linarith)
  nlinarith [hu,hg]

#print axioms capped_atom_square
end KiwiLean.R404.Shape
