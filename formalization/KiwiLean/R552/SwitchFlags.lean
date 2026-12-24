import KiwiLean.R552.SwitchMean
import KiwiLean.R552.SwitchScore

/-!
# Oriented switch flags, with a set of reserved vertices

The reserve will be the endpoints of the free edge whose degree
difference is being tested. The ordered flag (a,b,z) switches bz to az.
The reverse flag has the opposite score and the same free base event.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (σ : V → ℝ)

def eligible (a b z : V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ z ∉ S ∧ a ≠ b ∧ G.Adj a z ∧ G.Adj b z

instance (a b z : V) : Decidable (eligible G S a b z) := by
  unfold eligible; infer_instance

def delta (a b z : V) : ℝ :=
  if eligible G S a b z then σ a - σ b else 0

def base (a b z : V) (M : Finset (Sym2 V)) : Prop :=
  S ⊆ free M ∧ a ∈ free M ∧ b ∈ free M ∧ z ∈ free M

instance (a b z : V) (M : Finset (Sym2 V)) : Decidable (base S a b z M) := by
  unfold base; infer_instance

def selected (F : Test V) (a b z : V) : Test V := fun M =>
  if s(b,z) ∈ M then
    (if S ⊆ free M ∧ a ∈ free M then delta G S σ a b z * F M else 0)
  else 0

def inserted (F : Test V) (a b z : V) : Test V := fun M =>
  if base S a b z M then delta G S σ a b z * F (insert s(b,z) M) else 0

def movement (F : Test V) (a b z : V) : Test V := fun M =>
  if base S a b z M then delta G S σ a b z *
      (F (insert s(b,z) M) - F (insert s(a,z) M)) else 0

def triple (T : V → V → V → Test V) : Test V := fun M =>
  ∑ a, ∑ b, ∑ z, T a b z M

omit [Fintype V] in
lemma delta_flip (a b z : V) : delta G S σ b a z = -delta G S σ a b z := by
  have he : eligible G S b a z ↔ eligible G S a b z := by unfold eligible; grind
  unfold delta
  simp only [he]
  split <;> ring

omit [Fintype V] in
lemma delta_bound (hb : ∀ a b, |σ a - σ b| ≤ 2) (a b z : V) :
    |delta G S σ a b z| ≤ 2 := by
  unfold delta
  split
  · exact hb _ _
  · norm_num

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma triple_mean (x : ℝ) (T : V → V → V → Test V) :
    gibbsMean G x (triple T) = ∑ a, ∑ b, ∑ z, gibbsMean G x (T a b z) := by
  unfold triple
  simp_rw [mean_sum]

lemma expansion (F : Test V) :
    onFree S (fun M => score (delta G S σ) M * F M) = triple (selected G S σ F) := by
  funext M
  unfold onFree triple score selected row
  by_cases hs : S ⊆ free M
  · simp only [hs,true_and,ite_true,sum_mul]
    symm
    rw [← sum_subset (subset_univ (free M))]
    · apply sum_congr rfl
      intro a ha
      simp only [ha,ite_true,ite_mul,zero_mul]
    · intro a _ ha
      simp only [ite_eq_right ha,ite_self,sum_const_zero]
  · simp [hs]

lemma paired (F : Test V) (a b z : V) (M : Finset (Sym2 V)) :
    movement G S σ F a b z M =
      inserted G S σ F a b z M + inserted G S σ F b a z M := by
  have he : base S b a z M ↔ base S a b z M := by unfold base; tauto
  simp only [movement,inserted,he,delta_flip G S σ a b z]
  split <;> ring

lemma paired_sum (F : Test V) (M : Finset (Sym2 V)) :
    triple (movement G S σ F) M = 2 * triple (inserted G S σ F) M := by
  simp only [triple,paired,sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]

#print axioms paired_sum
end KiwiLean.R552.Switch
