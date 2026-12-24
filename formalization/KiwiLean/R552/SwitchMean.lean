import KiwiLean.R552.OccupancySlack

/-!
# Finite expectation rules and the antisymmetric score inequality

For a statistic Y and score X, an identity 2 E(YX) = A and bound
2 E(X²) ≤ K A imply A ≤ 2K E(Y²). The common event may have
arbitrary probability, including zero.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ)

abbrev Test (V : Type*) := Finset (Sym2 V) → ℝ

lemma mean_add (f g : Test V) :
    gibbsMean G x (fun M => f M + g M) = gibbsMean G x f + gibbsMean G x g := by
  simp only [gibbsMean,sum_add_distrib,mul_add,add_div]

lemma mean_mul (c : ℝ) (f : Test V) :
    gibbsMean G x (fun M => c * f M) = c * gibbsMean G x f := by
  simp only [gibbsMean,← mul_sum,← mul_div_assoc]
  simp only [mul_sum]
  exact congrArg (· / matchValue G x) (sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma mean_sum {ι : Type*} (T : Finset ι) (f : ι → Test V) :
    gibbsMean G x (fun M => ∑ i ∈ T, f i M) = ∑ i ∈ T, gibbsMean G x (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [gibbsMean]
  | @insert i T hi ih =>
    simp only [sum_insert hi,mean_add,ih]

lemma mean_le {x : ℝ} (hx : 0 ≤ x) {f g : Test V}
    (h : ∀ M, IsMatching G M → f M ≤ g M) :
    gibbsMean G x f ≤ gibbsMean G x g := by
  unfold gibbsMean
  apply div_le_div_of_nonneg_right _ (matchValue_pos G hx).le
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun M _ => h M.1 M.2.1) (pow_nonneg hx t)

variable [DecidableEq V]

def onFree (S : Finset V) (f : Test V) : Test V :=
  fun M => if S ⊆ free M then f M else 0

theorem score_inequality {x : ℝ} (hx : 0 ≤ x) {S : Finset V}
    {X Y : Test V} {A K : ℝ} (hK : 0 < K)
    (hy : 2 * gibbsMean G x (onFree S (fun M => X M * Y M)) = A)
    (hX : 2 * gibbsMean G x (onFree S (fun M => X M * X M)) ≤ K * A) :
    A ≤ 2 * K * gibbsMean G x (onFree S (fun M => Y M ^ 2)) := by
  have hh : gibbsMean G x (fun M => (2*K) * onFree S (fun N => X N * Y N) M) ≤
      gibbsMean G x (fun M => K^2 * onFree S (fun N => Y N ^ 2) M +
        onFree S (fun N => X N * X N) M) := by
    apply mean_le G hx
    intro M _
    by_cases h : S ⊆ free M
    · simp only [onFree,ite_eq_left h]
      linarith [sq_nonneg (K*Y M-X M)]
    · simp [onFree,h]
  rw [mean_mul,mean_add,mean_mul] at hh
  apply le_of_mul_le_mul_left _ hK
  linarith only [hh,hX,congrArg (K * ·) hy]

#print axioms score_inequality
end KiwiLean.R552.Switch
