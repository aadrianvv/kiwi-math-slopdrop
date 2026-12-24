module

public import KiwiLean.R420.SignatureBound

public section

/-! # Counting the two parities of restrictions by degree -/
noncomputable section
namespace KiwiLean.R420.Shell
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ} [Fintype (Facet Δ d)]
    (S : Shell Δ d) (interp : Interpolates Δ θ)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (t : PositiveTrace Δ θ tr)
local notation "F" => Facet Δ d

@[expose] def parityCount (m k : ℕ) := (S.below k ∩ S.opposite m).card

@[expose] def prev (k : ℕ) :=
  (Finset.univ.filter fun s : F => (S.R s).card + 1 = k).card

omit [Fintype V] in
theorem prev_succ (k : ℕ) : S.prev (k+1) = (S.level k).card := by simp [prev,level]

omit [Fintype V] in
theorem below_succ (k : ℕ) : (S.below (k+1)).card = (S.below k).card + (S.level k).card := by
  have eq : S.below (k+1) = S.below k ∪ S.level k := by
    ext s
    simp [below,level,le_iff_lt_or_eq]
  rw [eq,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro s h g
  exact (Finset.mem_filter.mp h).2.ne (Finset.mem_filter.mp g).2

omit [Fintype V] in
theorem parity_succ (m k : ℕ) : S.parityCount m (k+1) =
    S.parityCount m k + if (-1:ℝ)^k = (-1:ℝ)^m then 0 else (S.level k).card := by
  unfold parityCount
  split
  · rename_i h
    rw [add_zero]
    congr 1
    ext s
    simp only [Finset.mem_inter,below,opposite,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases size : (S.R s).card = k
    · simp [size,h]
    rw [show (S.R s).card < k+1 ↔ (S.R s).card < k by omega]
  rename_i h
  have eq : S.below (k+1) ∩ S.opposite m = S.below k ∩ S.opposite m ∪ S.level k := by
    ext s
    simp only [Finset.mem_inter,Finset.mem_union,below,opposite,level,Finset.mem_filter,
      Finset.mem_univ,true_and]
    by_cases size : (S.R s).card = k
    · simp [size,h]
    rw [show (S.R s).card < k+1 ↔ (S.R s).card < k by omega,or_iff_left size]
  rw [eq,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro s a b
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp a).1).2.ne (Finset.mem_filter.mp b).2

include interp t

theorem reverse_count (m k : ℕ) : S.reverse.parityCount m k = S.parityCount m k := by
  induction k with
  | zero => simp [parityCount,below]
  | succ k ih =>
    rw [parity_succ,parity_succ,ih,S.reverse.level_card interp t,S.level_card interp t]

theorem prev_rank {k : ℕ} (le : k ≤ d+1) :
    S.prev k = finrank ℝ (linear Δ θ ^ (d+1-k) : Submodule ℝ _) := by
  rw [← S.reverse.level_card interp t]
  unfold prev level
  congr 1
  ext s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change _ ↔ (S.C s).card = _
  have := S.dual s
  omega

theorem opposite_count (dim : m+m=d) : (S.opposite m).card = 2 * S.parityCount m m := by
  have signs (s : F) : (-1:ℝ)^(S.R s).card = (-1:ℝ)^(S.C s).card := by
    have e : (-1:ℝ)^d = 1 := by rw [← dim,← two_mul,pow_mul,neg_one_sq,one_pow]
    calc
      _ = (-1:ℝ)^(S.R s).card * (-1:ℝ)^(2 * (S.C s).card) := by
        rw [pow_mul,neg_one_sq,one_pow,mul_one]
      _ = _ := by
        rw [← pow_add,show (S.R s).card + 2 * (S.C s).card = d+(S.C s).card by
          have := S.dual s; omega,pow_add,e,one_mul]
  have eq : S.opposite m = (S.below m ∩ S.opposite m) ∪
      (S.reverse.below m ∩ S.reverse.opposite m) := by
    ext s
    simp only [Finset.mem_union,Finset.mem_inter,below,opposite,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rw [show S.reverse.R = S.C from rfl,signs]
    have := S.dual s
    by_cases size : (S.C s).card = m
    · simp [size]
    by_cases lo : (S.C s).card < m
    · simp [lo]
    simp [lo,show (S.R s).card < m by omega]
  have dis : Disjoint (S.below m ∩ S.opposite m) (S.reverse.below m ∩ S.reverse.opposite m) := by
    apply Finset.disjoint_left.mpr
    intro s ha hb
    have a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
    have b : (S.C s).card < m := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
    have := S.dual s
    omega
  rw [eq,Finset.card_union_of_disjoint dis,two_mul]
  exact congrArg (_ + ·) (S.reverse_count interp t m m)

#print axioms opposite_count
end KiwiLean.R420.Shell
