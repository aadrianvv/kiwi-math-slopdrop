import KiwiLean.R412.AffineBalance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# R412 §7: exposing private coefficients in order

Count the successes on a finite product grid before dividing by its
cardinality. At each step swap the private coefficient with one extra
uniform draw. Earlier tests must be invariant under this swap; no such
assumption is needed for the eventual winning events. In particular we
never condition on the random choice of maximizing pair or assigned edge.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412.PrivateGrid

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}

/-- Unnormalized mass for the uniform product of finite grids. -/
def mass {X : Type*} [Fintype X] (P : X → Prop) : ℝ :=
  ((univ.filter P).card : ℝ)

theorem mass_mono {X : Type*} [Fintype X] {P Q : X → Prop}
    (h : ∀ x, P x → Q x) : mass P ≤ mass Q := by
  unfold mass
  exact Nat.cast_le.mpr (card_le_card (fun ⦃x⦄ hx => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩))

private def swapDraw (slot : Ω) : ((Ω → Fin m) × Fin m) ≃ ((Ω → Fin m) × Fin m) :=
  let f := fun z : (Ω → Fin m) × Fin m => (update z.1 slot z.2, z.1 slot)
  have h : LeftInverse f f := by
    rintro ⟨σ,j⟩
    simp [f,update_idem,update_eq_self]
  ⟨f,f,h,h⟩

theorem swap_count (slot : Ω) (P : (Ω → Fin m) → Prop) :
    mass P * m = ∑ σ : Ω → Fin m, mass (fun j => P (update σ slot j)) := by
  let f := fun z : (Ω → Fin m) × Fin m => if P z.1 then (1:ℝ) else 0
  have hh := (swapDraw (m := m) slot).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  unfold mass
  simp only [← sum_boole]
  refine Eq.trans ?_ hh.symm
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro σ _
  change _ = ∑ _j : Fin m, if P σ then (1:ℝ) else 0
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

/-- One step of the exposure, in probability units for the conditional bound. -/
theorem expose (hm : 0 < m) (slot : Ω) (P Q : (Ω → Fin m) → Prop) {c : ℝ}
    (hP : ∀ σ j, P (update σ slot j) ↔ P σ)
    (hQ : ∀ σ, mass (fun j => Q (update σ slot j)) ≤ m*c) :
    mass (fun σ => P σ ∧ Q σ) ≤ mass P * c := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by exact_mod_cast hm)
  rw [swap_count slot,mul_right_comm (mass P),swap_count slot,sum_mul]
  refine sum_le_sum ?_
  intro σ _
  by_cases hp : P σ
  · simpa only [mass,hP,hp,true_and,filter_true,card_univ,Fintype.card_fin] using hQ σ
  · simp [mass,hP,hp]

/-- Product bound for any event implying the ordered tests. Its own
dependence on the coefficients can be completely arbitrary. -/
theorem product_bound [LinearOrder ι] (hm : 0 < m) (S : Finset ι) (slot : ι → Ω)
    (test : ι → (Ω → Fin m) → Prop) (c : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i)
    (hi : ∀ i ∈ S, ∀ k ∈ S, i < k → ∀ σ j, test i (update σ (slot k) j) ↔ test i σ)
    (hw : ∀ i ∈ S, ∀ σ, mass (fun j => test i (update σ (slot i) j)) ≤ m*c i)
    (event : (Ω → Fin m) → Prop) (h : ∀ σ, event σ → ∀ i ∈ S, test i σ) :
    mass event ≤ (Fintype.card (Ω → Fin m) : ℝ) * ∏ i ∈ S, c i := by
  refine (mass_mono (Q := fun σ => ∀ i ∈ S, test i σ) h).trans ?_
  clear h event
  induction S using induction_on_max with
  | empty => simp [mass]
  | insert k S hk ih =>
    have hks : k ∉ S := fun hs => lt_irrefl _ (hk k hs)
    have h₁ := mem_insert_self k S
    have h₂ {i : ι} (h : i ∈ S) : i ∈ insert k S := mem_insert.mpr (Or.inr h)
    have hold := ih (fun i h => hc i (h₂ h))
      (fun i h j h' => hi i (h₂ h) j (h₂ h')) (fun i h => hw i (h₂ h))
    have step := expose hm (slot k) (fun σ => ∀ i ∈ S, test i σ) (test k)
      (fun σ j => forall_congr' fun i => forall_congr' fun h => hi i (h₂ h) k h₁ (hk i h) σ j)
      (hw k h₁)
    rw [prod_insert hks,mul_comm (c k),← mul_assoc]
    refine le_trans ?_ (step.trans (mul_le_mul_of_nonneg_right hold (hc k h₁)))
    exact mass_mono fun σ he => ⟨fun i h => he i (h₂ h),he k h₁⟩

end KiwiLean.R412.PrivateGrid
