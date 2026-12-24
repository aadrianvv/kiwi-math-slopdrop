import KiwiLean.R412.PartitionBatch

/-!
# R412: the sparse padded partitions of POLYLOG §3

M = 4096k for any k ≥ 1 with 2n ≤ 2^k. In particular k can be the
manuscript's ceiling logarithm, optionally multiplied by the fixed
topology factor. The rejection sampler uses M finite trials per batch
and has expected number of batches at most two.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts
open PrivateGrid

variable {X : Type*} [Fintype X] {k M : ℕ} (D : PseudoMetricSpace X) {U : ℝ}

def Partitions (D : PseudoMetricSpace X) (U : ℝ) (M : ℕ) (c : Fin M → X → X) : Prop :=
  (∀ i x y, c i x = c i y → pdist D x y < U) ∧
  (∀ x, ∃ i, ∀ y, pdist D x y ≤ U/(8*M) → c i y = c i x) ∧
  ∀ i x, ((univ.filter fun y => pdist D x y ≤ U/(8*M)).image (c i)).card ≤ M

theorem batch_partitions (hU : 0 < U) (hM : 0 < M) {u : Batch X M}
    (h : ¬ fails D (U/(8*M)) u) :
    Partitions D U M (fun i => winner D (U/(8*M)) (u i)) := by
  let p := U/(8*M)
  have hp : 0 < p := by unfold p; positivity
  have hv (i : Fin M) : valid (u i) := by
    by_contra hv
    exact h (.inl ⟨i,hv⟩)
  refine ⟨?_,?_,?_⟩
  · intro i x y he
    refine (diameter D p hp.le (hv i) he).trans_lt ?_
    unfold p
    have hm : (0:ℝ) < M := by positivity
    field_simp
    linarith
  · intro x
    by_contra! hnone
    apply h
    refine .inr (.inr ⟨x,?_⟩)
    intro i hi
    obtain ⟨y,hy,he⟩ := hnone i
    exact he (hi y hy)
  · intro i x
    apply le_trans (card_le_card (colors_subset D p (u i) x))
    by_contra! hh
    exact h (.inr (.inl ⟨i,x,mem_filter.mpr ⟨mem_univ _,hv i,hh.le⟩⟩))

theorem trial_size {n : ℕ} (hk : 1 ≤ k) (hn : 2*n ≤ 2^k) :
    2*n*(2*(4096*k)+1) ≤ 2^(64*k) := by
  have h₁ : 2*(4096*k)+1 ≤ 2^14 * 2^k := by
    have : k < 2^k := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ 2^k * (2^14 * 2^k) := Nat.mul_le_mul hn h₁
    _ = 2^(k+(14+k)) := by rw [pow_add,pow_add]
    _ ≤ 2^(64*k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem half_batches (hU : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    let M := 4096*k
    2 * mass (fails (M := M) D (U/(8*M))) ≤ Fintype.card (Batch X M) := by
  intro M
  have hm : 0 < M := by unfold M; omega
  have hh := prob_fails (M := M) D (p := U/(8*M)) (by positivity)
    (r := 64*k) (by unfold M; omega)
    (hn.trans (Nat.pow_le_pow_right (by decide) (by unfold M; omega))) (trial_size hk hn)
  have hp : (0:ℝ) < Fintype.card (Batch X M) := by exact_mod_cast Fintype.card_pos
  rw [prob,div_le_iff₀ hp] at hh
  linarith

theorem expected_batches (hU : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    let M := 4096*k
    ∃ B : ℝ, HasSum (rejectPrefix (fails (M := M) D (U/(8*M)))) B ∧ B ≤ 2 :=
  expected_draws _ (half_batches D hU hk hn)

theorem exists_partitions (hU : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ c, Partitions D U (4096*k) c := by
  let M := 4096*k
  have he : ∃ u : Batch X M, ¬fails D (U/(8*M)) u := by
    by_contra! h
    have hh : 2 * mass (fails (M := M) D (U/(8*M))) ≤ Fintype.card (Batch X M) :=
      half_batches D hU hk hn
    simp only [mass,h,filter_true,card_univ] at hh
    have hp : (0:ℝ) < Fintype.card (Batch X M) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨u,hu⟩ := he
  exact ⟨_,batch_partitions D hU (by omega) hu⟩

theorem sparse_padded [Nonempty X] (hU : 0 < U) (b : ℕ) :
    let M := 4096*((b+1)^2 * Nat.clog 2 (2*Fintype.card X))
    ∃ c, Partitions D U M c := by
  have hn := Fintype.card_pos (α := X)
  have hk : 1 ≤ Nat.clog 2 (2 * Fintype.card X) := Nat.clog_pos (by decide) (by omega)
  have hm : Nat.clog 2 (2*Fintype.card X) ≤ (b+1)^2 * Nat.clog 2 (2*Fintype.card X) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact exists_partitions D hU (hk.trans hm)
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) hm))

end KiwiLean.R412.Shifts
