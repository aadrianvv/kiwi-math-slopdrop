module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Lattice
@[expose] public section
namespace KiwiLean.P3a
open Finset
variable {ι : Type*} [Fintype ι]

/-- Ordered representations from a common set. The index distinguishes equal weights. -/
def Rep (w : ι → ℕ) (A : Set ℕ) (n : ℕ) :=
  {x : ι → ℕ // (∀ i, x i ∈ A) ∧ ∑ i, w i * x i = n}

noncomputable def repCount (w : ι → ℕ) (A : Set ℕ) (n : ℕ) := Nat.card (Rep w A n)

/-- Move a normalized representing set into the positive integers. -/
def positiveShift (A : Set ℕ) : Set ℕ := Nat.succ '' A

def shiftEquiv (w : ι → ℕ) (A : Set ℕ) (n : ℕ) :
    Rep w A n ≃ Rep w (positiveShift A) (n + ∑ i, w i) where
  toFun x := ⟨fun i => x.val i + 1, fun i => ⟨_,x.property.1 i,rfl⟩, by
    simp only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib, x.property.2]⟩
  invFun y := ⟨fun i => (y.val i).pred, fun i => by
    obtain ⟨a,ha,he⟩ := y.property.1 i
    simpa [← he] using ha, by
    have h (i : ι) : y.val i = (y.val i).pred + 1 := by
      obtain ⟨a,_,he⟩ := y.property.1 i
      simp [← he]
    have he := y.property.2
    conv at he => lhs; arg 2; ext i; rw [h i]
    simpa only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib, Nat.add_left_inj] using he⟩
  left_inv x := Subtype.ext (funext fun _ => rfl)
  right_inv y := Subtype.ext (funext fun i => by
    obtain ⟨a,_,he⟩ := y.property.1 i
    simp [← he])

theorem exists_positive_shift {w : ι → ℕ} {A : Set ℕ} {c N : ℕ}
    (h : ∀ n ≥ N, repCount w A n = c) :
    ∃ B : Set ℕ, (∀ x ∈ B, 0 < x) ∧ ∀ n ≥ N + ∑ i, w i, repCount w B n = c := by
  refine ⟨positiveShift A, fun _ ⟨a,_,he⟩ => he ▸ Nat.succ_pos a, ?_⟩
  intro n hn
  let k := n - ∑ i, w i
  have hk : N ≤ k := by dsimp [k]; omega
  have he : k + ∑ i, w i = n := by dsimp [k]; omega
  calc
    repCount w (positiveShift A) n = repCount w (positiveShift A) (k + ∑ i, w i) := congrArg _ he.symm
    _ = repCount w A k := (Nat.card_congr (shiftEquiv w A k)).symm
    _ = c := h k hk

theorem finiteRep {w : ι → ℕ} (hw : ∀ i, 0 < w i) (A : Set ℕ) (n : ℕ) :
    Finite (Rep w A n) := by
  have bound (x : Rep w A n) (i : ι) : x.val i ≤ n := by
    calc
      x.val i ≤ w i * x.val i := Nat.le_mul_of_pos_left _ (hw i)
      _ ≤ ∑ j, w j * x.val j := Finset.single_le_sum (f := fun j => w j * x.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := x.property.2
  let f (x : Rep w A n) (i : ι) : Fin (n+1) := ⟨x.val i, Nat.lt_succ_of_le (bound x i)⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))

theorem infinite_of_eventual_positive {w : ι → ℕ} {A : Set ℕ} {c N : ℕ}
    (hc : 0 < c) (h : ∀ n ≥ N, repCount w A n = c) : A.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M,hM⟩
  let K := ∑ i, w i * M
  let n := N + K + 1
  have hn : repCount w A n ≠ 0 := (h n (by dsimp [n]; omega)).trans_ne (Nat.ne_of_gt hc)
  have hne : Nonempty (Rep w A n) := by
    by_contra! hempty
    exact hn (by simp [repCount])
  obtain ⟨x⟩ := hne
  have hb : n ≤ K := x.property.2 ▸ Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hM (x.property.1 i))
  dsimp [n] at hb
  omega

#print axioms exists_positive_shift
#print axioms infinite_of_eventual_positive
end KiwiLean.P3a
