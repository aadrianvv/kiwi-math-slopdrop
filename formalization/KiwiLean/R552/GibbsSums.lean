import KiwiLean.R552.GibbsInsertion

/-! # Finite sums and support-sensitive congruence for Gibbs expectations -/

set_option autoImplicit false

open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem gibbsMean_congr (x : ℝ) {f g : Finset (Sym2 V) → ℝ}
    (h : ∀ M : Matching G, f M.1 = g M.1) :
    gibbsMean G x f = gibbsMean G x g := by
  unfold gibbsMean
  apply congrArg (· / matchValue G x)
  refine Finset.sum_congr rfl fun t _ => congrArg (x^t * ·) ?_
  exact Finset.sum_congr rfl fun M _ => h ⟨M.1,M.2.1⟩

theorem gibbsMean_add (x : ℝ) (f g : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => f M + g M) = gibbsMean G x f + gibbsMean G x g := by
  simp only [gibbsMean, Finset.sum_add_distrib, mul_add, add_div]

theorem gibbsMean_sum {I : Type*} (x : ℝ) (S : Finset I) (f : I → Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => ∑ i ∈ S, f i M) = ∑ i ∈ S, gibbsMean G x (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gibbsMean]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi,gibbsMean_add,ih]

theorem gibbsMean_nonneg {x : ℝ} (hx : 0 ≤ x) {f : Finset (Sym2 V) → ℝ}
    (hf : ∀ M : Matching G, 0 ≤ f M.1) : 0 ≤ gibbsMean G x f := by
  unfold gibbsMean
  apply div_nonneg _ (matchValue_pos G hx).le
  exact Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hx _) <|
    Finset.sum_nonneg fun M _ => hf ⟨M.1,M.2.1⟩

theorem gibbsMean_preserving (x : ℝ) (σ : Finset (Sym2 V) → Finset (Sym2 V))
    (hf : Function.Involutive σ) (hm : ∀ M, IsMatching G M → IsMatching G (σ M))
    (hc : ∀ M, (σ M).card = M.card) (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => f (σ M)) = gibbsMean G x f := by
  have H (t : ℕ) : ∑ M : SizedMatching G t, f (σ M.1) = ∑ M : SizedMatching G t, f M.1 := by
    let e : SizedMatching G t ≃ SizedMatching G t :=
      { toFun M := ⟨σ M.1, hm _ M.2.1, (hc _).trans M.2.2⟩
        invFun M := ⟨σ M.1,hm _ M.2.1,(hc _).trans M.2.2⟩
        left_inv M := Subtype.ext (hf M.1)
        right_inv M := Subtype.ext (hf M.1) }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  simp only [gibbsMean,H]

end KiwiLean.R552
