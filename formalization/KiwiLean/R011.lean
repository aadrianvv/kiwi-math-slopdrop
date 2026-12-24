import KiwiLean.R011Equality
import KiwiLean.R011Union

/-! R011. The Ahlswede–Cai–Zhang product theorem and all equality cases.
The union and intersection maxima are `acz_union` and `acz_intersection`.
The two formulations are related by complementing each member of each family. -/

namespace KiwiLean.R011
open Finset

/-- The optimization formula in the original conjecture agrees with the
piecewise closed form `opt`. Every term in this maximum is attained. -/
theorem acz_formula (n t : ℕ) (ht : t ≤ n) :
    IsGreatest {p : ℚ | ∃ m ≤ n-t, p = 2^m * ((n-m).choose t : ℚ)} (opt n t) := by
  refine ⟨opt_attain ht,?_⟩
  rintro p ⟨m,hm,rfl⟩
  obtain ⟨A,B,h,e⟩ := attainable n t m (by omega)
  exact (acz_intersection n t ht).2 ⟨A,B,h,by exact_mod_cast e.symm⟩

/-- All extremizers in the intersection formulation. For larger ground sets
`Form` specifies singleton and doubleton blocks and the two free sets. -/
def Extremal {n : ℕ} (A B : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  if t = 0 then ∃ X ⊆ univ, A = X.powerset ∧ B = (univ \ X).powerset
  else if n+1 ≤ 2*t then
    (A = {univ} ∧ B = univ.powersetCard t) ∨ (B = {univ} ∧ A = univ.powersetCard t)
  else Form univ A B t ∨ Form univ B A t

theorem acz_intersection_equality {n t : ℕ} (ht : t ≤ n)
    {A B : Finset (Finset (Fin n))} (h : Cross A B t) :
    (A.card : ℚ)*B.card = opt n t ↔ Extremal A B t := by
  have ha : OnGround univ A := fun _ _ => subset_univ _
  have hb : OnGround univ B := fun _ _ => subset_univ _
  have size : (univ : Finset (Fin n)).card = n := by simp
  unfold Extremal
  split
  · subst t
    simpa only [size] using (zero_equality ha hb h).2
  split
  · simpa only [size] using acz_small_equality ha hb h (by omega) (by omega)
  · simpa only [size] using acz_equality ha hb h (by omega) (by omega)

/-- Direct equality criterion for constant union size δ, including δ = n. -/
theorem acz_union_equality {n δ : ℕ} {A B : Finset (Finset (Fin n))}
    (h : ∀ a ∈ A, ∀ b ∈ B, (a ∪ b).card = δ) :
    (A.card : ℚ)*B.card = opt n (n-δ) ↔
      Extremal (A.image (fun a => aᶜ)) (B.image (fun b => bᶜ)) (n-δ) := by
  have cross : Cross (A.image (fun a => aᶜ)) (B.image (fun b => bᶜ)) (n-δ) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [← compl_union,card_compl,Fintype.card_fin,h a ha b hb]
  have inj : Function.Injective (fun a : Finset (Fin n) => aᶜ) :=
    fun a b eq => by simpa using congrArg (fun x : Finset (Fin n) => xᶜ) eq
  rw [← acz_intersection_equality (Nat.sub_le n δ) cross,
    card_image_of_injective _ inj,card_image_of_injective _ inj]

#print axioms acz_formula
#print axioms acz_intersection_equality
#print axioms acz_union_equality
end KiwiLean.R011
