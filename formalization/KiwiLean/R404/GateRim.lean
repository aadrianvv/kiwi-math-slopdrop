import KiwiLean.R404.Dec23NolinRhombusWords

/-! A coordinate on the lattice square, with one extra bottom side
after completing a turn. Consecutive integer parameters are adjacent.
The extension past the bottom left corner is convenient for routing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set

def rimAt (r j : ℤ) : Site :=
  if j ≤ 2*r then (j-r,-r)
  else if j ≤ 4*r then (r,j-3*r)
  else if j ≤ 6*r then (5*r-j,r)
  else if j ≤ 8*r then (-r,7*r-j)
  else (j-9*r,-r)

theorem rim_bounds {R : ℕ} (rp : 2 ≤ R) {x : Site} (hx : latticeDist 0 x = R) :
    0 ≤ rimKey R x ∧ rimKey R x < 8*(R:ℤ) := by
  simp only [latticeDist,sub_zero,siteRadius] at hx
  unfold rimKey
  split_ifs <;> omega

theorem rimAt_key {R : ℕ} {x : Site} (hx : latticeDist 0 x = R) :
    rimAt R (rimKey R x) = x := by
  simp only [latticeDist,sub_zero,siteRadius] at hx
  unfold rimKey
  split_ifs <;> unfold rimAt <;> split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

theorem rimAt_dist {r j : ℤ} (lo : 0 ≤ j) (hi : j ≤ 10*r) :
    (latticeDist 0 (rimAt r j) : ℤ) = r := by
  simp only [latticeDist,sub_zero,siteRadius,rimAt]
  split_ifs <;> dsimp only <;> omega

theorem key_rimAt {R : ℕ} {j : ℤ} (_lo : 0 ≤ j) (hi : j < 8*(R:ℤ)) :
    rimKey R (rimAt R j) = j := by
  unfold rimAt
  split_ifs <;> simp only [rimKey] <;> split_ifs <;> omega

theorem rimAt_edge {R : ℕ} (_rp : 2 ≤ R) {j : ℤ} (_lo : 0 ≤ j) (hi : j+1 < 8*(R:ℤ)) :
    adjacent (rimAt R j) (rimAt R (j+1)) := by
  simp only [adjacent,rimAt,abs_eq_max_neg]
  split_ifs <;> dsimp only <;> omega

theorem rim_walk {R : ℕ} (rp : 2 ≤ R) {x y : Site} (hx : latticeDist 0 x = R)
    (hy : latticeDist 0 y = R) (le : rimKey R x ≤ rimKey R y) :
    Walk {z | latticeDist 0 z = R ∧ rimKey R z ∈ Icc (rimKey R x) (rimKey R y)} x y := by
  let V := {z | latticeDist 0 z = R ∧ rimKey R z ∈ Icc (rimKey R x) (rimKey R y)}
  have low := (rim_bounds rp hx).1
  have high := (rim_bounds rp hy).2
  have travel (n : ℕ) (hn : rimKey R x + n ≤ rimKey R y) :
      Walk V x (rimAt R (rimKey R x + n)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,rimAt_key hx]
      exact .refl ⟨hx,le_rfl,le⟩
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      apply (ih (by omega)).tail (rimAt_edge rp (by omega) (by omega))
      refine ⟨?_,?_⟩
      · exact_mod_cast rimAt_dist (r:=(R:ℤ)) (j:=rimKey R x + n + 1) (by omega) (by omega)
      · rw [key_rimAt (by omega) (by omega)]
        exact ⟨by omega,by omega⟩
  have eq : rimKey R x + ((rimKey R y - rimKey R x).toNat : ℤ) = rimKey R y := by omega
  have endpt := travel _ eq.le
  rwa [eq,rimAt_key hy] at endpt

#print axioms rim_walk
end KiwiLean.R404.Triangular.Nolin.Gates
