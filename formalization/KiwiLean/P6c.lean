import KiwiLean.P6c.SparseFinal
import KiwiLean.P6c.JoinAttainment
import KiwiLean.P6c.RegimeParameters
import KiwiLean.P6c.AffineParameters
import KiwiLean.P6c.PatternCorollaries
import KiwiLean.P6c.SingleTransition

/-! The exact eventual Fishburn–Trotter classification in the linear
regime, for each admissible integer comparison count. -/
namespace KiwiLean.P6c
open Finset
open KiwiLean.P6a KiwiLean.P6c.Structure KiwiLean.P6c.Global
noncomputable section

/-- The noninteger slope, complete-join, and fixed-shortfall conclusions.
Here r−1<a≤r, or equivalently r is the ceiling of the positive slope. -/
def AffineClassification (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V]
    (r : ℕ) (a b : ℚ) : Prop :=
  let n := Fintype.card V
  let m := comparisonCount V
  if a < (r:ℚ) then
    (MaximalAtCount V ↔ CanonicalUpToDual V (n-r) (selected r (n-r) m ((r:ℚ)-a)))
  else if 0 ≤ b+(r:ℚ)^2 then
    ∃ c : ℕ, b+(r:ℚ)^2 = (c:ℚ) ∧ m = r*(n-r)+c ∧
      (MaximalAtCount V ↔ ∃ C : Finset V, C.card = r ∧ Join.Pattern C c) ∧
      (MaximalAtCount V ↔ extensions V*(c+1) = r.factorial*(n-r).factorial)
  else
    (MaximalAtCount V ↔ CanonicalUpToDual V (n-r) (rounded r m))

private theorem selected_one (N m : ℕ) (D : ℚ) :
    selected 1 N m D = fun _ ↦ m := by
  funext i
  unfold selected
  split
  · simp
  · simp only [rounded,Nat.mod_one,Nat.div_one,not_lt_zero,ite_false,add_zero]

/-- Every sufficiently large order at an exact admissible comparison
count is an extremizer if and only if it has the selected shape. The
complete-join clause also gives the exact maximum. -/
theorem eventual_affine_classification (r : ℕ) (a b : ℚ)
    (hr : 0 < r) (ha : (r:ℚ)-1 < a) (har : a ≤ r)
    (hadm : ∃ n m : ℕ, (m:ℚ) = a*n+b) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → (comparisonCount V:ℚ) = a*Fintype.card V+b →
      AffineClassification V r a b := by
  rcases affine_regimes r a b har hadm with hsmall | hsurplus | hshortfall
  · obtain ⟨halt,N₀,_,hcap⟩ := hsmall
    by_cases hr₂ : 2 ≤ r
    · obtain ⟨M,hM⟩ := eventual_sparse_affine r a b hr₂ ha halt
      refine ⟨M,?_⟩
      intro V _ _ _ hn hm
      simpa only [AffineClassification,ite_eq_left halt] using hM V hn hm
    · have h₁ : r=1 := by omega
      subst r
      obtain ⟨M,hM⟩ := eventual_sparse_singleton a b (by simpa using ha) har
      refine ⟨max M N₀,?_⟩
      intro V _ _ _ hn hm
      have hh := hcap (Fintype.card V) (comparisonCount V) ((max_le_iff.mp hn).2) hm
      simpa only [AffineClassification,ite_eq_left halt,selected_one] using
        hM V ((max_le_iff.mp hn).1) hm (by simpa using hh)
  · obtain ⟨he,hpos,c,hc,hcount⟩ := hsurplus
    subst a
    obtain ⟨M,hM⟩ := Join.complete_join r c hr
    refine ⟨max r M,?_⟩
    intro V _ _ _ hn hm
    have H := (hcount (Fintype.card V) (comparisonCount V) ((max_le_iff.mp hn).1)).mp hm
    have H' := hM V ((max_le_iff.mp hn).2) H
    simp only [AffineClassification,lt_irrefl,ite_false,ite_eq_left hpos]
    exact ⟨c,hc,H,H'⟩
  · obtain ⟨he,hneg,c,hcp,hc,hcount⟩ := hshortfall
    subst a
    obtain ⟨M,hM⟩ := eventual_sparse_shortfall r c hr hcp
    refine ⟨max r M,?_⟩
    intro V _ _ _ hn hm
    have H := (hcount (Fintype.card V) (comparisonCount V) ((max_le_iff.mp hn).1)).mp hm
    simpa only [AffineClassification,lt_irrefl,ite_false,ite_eq_right (not_le_of_gt hneg)] using
      hM V ((max_le_iff.mp hn).2) H

#print axioms eventual_affine_classification

/-- The linear Fishburn–Trotter theorem for the original real parameters.
It includes attained two-sided growth of the maximum at every sufficiently
large admissible integer pair, and an iff classification of every
maximizer on every finite ground type. -/
theorem linear_fishburn_trotter (r : ℕ) {a b : ℝ} (hr : 0 < r)
    (hlo : (r:ℝ)-1 < a) (hhi : a ≤ (r:ℝ))
    (hadm : Set.Infinite {n : ℕ | ∃ m : ℕ, (m:ℝ) = a*n+b}) :
    ∃ (A B : ℚ) (F G n₀ : ℕ), (A:ℝ)=a ∧ (B:ℝ)=b ∧ 0<F ∧ 0<G ∧
      (∀ n m : ℕ, n₀ ≤ n → (m:ℝ)=a*n+b →
        ∃ k : ℕ, IsMaxCount n m k ∧ n.factorial ≤ F*n^r*k ∧ n^r*k ≤ G*n.factorial) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
        n₀ ≤ Fintype.card V → (comparisonCount V:ℝ)=a*Fintype.card V+b →
        AffineClassification V r A B) := by
  obtain ⟨A,B,hA,hB,h⟩ := infinite_admissible_rational hadm
  have ha : (r:ℚ)-1<A := by rw [← hA] at hlo; exact_mod_cast hlo
  have hAr : A≤(r:ℚ) := by rw [← hA] at hhi; exact_mod_cast hhi
  obtain ⟨n,m,hm⟩ := hadm.nonempty
  have hm' : (m:ℚ)=A*n+B := (h n m).mp hm
  obtain ⟨M,hM⟩ := eventual_affine_classification r A B hr ha hAr ⟨n,m,hm'⟩
  obtain ⟨F,G,L,hF,hG,hL⟩ := attained_growth r A B hr ha hAr
  refine ⟨A,B,F,G,max M L,hA,hB,hF,hG,?_,?_⟩
  · intro j k hj hk
    exact hL j k ((max_le_iff.mp hj).2) ((h j k).mp hk)
  · intro V _ _ _ hn hcount
    exact hM V ((max_le_iff.mp hn).1) ((h _ _).mp hcount)

#print axioms linear_fishburn_trotter
end
end KiwiLean.P6c
