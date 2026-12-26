import KiwiLean.R404.DriveLimit

/-! A sparse choice of signals splits the compensated observable
multiplicatively. The signal selected for one round may depend on all
the revealed sites, with at most one selection per round. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {ι : Type} [Fintype ι]

theorem sparse_factor (a : ι → ℝ)
    (sparse : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) (w d : ℝ) :
    factor (∑ i, a i) w d = ∏ i, factor (a i) w d := by
  have zero : factor 0 w d = 1 := by simp [factor,phase]
  by_cases all : ∀ i, a i = 0
  · simp [all,zero]
  push Not at all
  obtain ⟨i,hi⟩ := all
  have single (j : ι) (_ : j ∈ Finset.univ) (ne : j ≠ i) : a j = 0 :=
    by_contra fun h => ne (sparse j i h hi)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) single]
  symm
  apply Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
  intro j hj ne
  rw [single j hj ne,zero]

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)
    (T : ℝ) (g : ι → ℕ → P.pos → ℝ)

def Sparse : Prop := ∀ k y i j, g i k y ≠ 0 → g j k y ≠ 0 → i = j

theorem run_sum (sep : Sparse P g) (k : ℕ) (y : P.pos) (ω : Config) :
    run P T (fun j z => ∑ i, g i j z) k y ω =
      ∏ i, run P T (g i) k y ω := by
  induction k generalizing y with
  | zero => simp [run]
  | succ k ih =>
    by_cases early : (P.view y).state.clock < T
    · cases active : P.rule y with
      | halt => simp [run,early,active]
      | go _ r =>
        simp only [run,ite_eq_left early,active,Finset.prod_mul_distrib,ih]
        exact congrArg (· * _) (sparse_factor (fun i => g i k y) (sep k y) (r.tip ω) (step r ω))
    simp [run,early]

theorem channels (sep : Sparse P g) (t : ι → ℝ) (ω : Config) :
    run P T (fun j z => ∑ i, t i * g i j z) U.ncard P.first ω =
      ∏ i, factor (t i) (sample P T (g i) ω).1 (sample P T (g i) ω).2 := by
  have h : Sparse P (fun i j z => t i * g i j z) := by
    intro k y i j a b
    exact sep k y i j (fun e => a (by simp [e])) (fun e => b (by simp [e]))
  rw [run_sum P T _ h]
  exact Finset.prod_congr rfl fun i _ => encoded P T (g i) (t i) _ _ _

#print axioms channels

end
end KiwiLean.R404.Triangular.Drive
