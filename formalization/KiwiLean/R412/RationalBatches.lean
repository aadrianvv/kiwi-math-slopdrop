import KiwiLean.R412.PartitionTest

/-!
# R412: actual rational padded partitions, including the seed convention

For n vertices and M = 4096k with 2n ≤ 2^k, a batch asks for exactly
M n words, each M+5 bits. The probability of `none` is at most 1/2.
Every accepted result gives the checked partition and a queried
padding witness at every point, with self-represented cells.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Shifts.Exact
open PrivateGrid Bump.Tower

variable {X : Type*} [Fintype X] {M k : ℕ} {D : PseudoMetricSpace X}
  {d : X → X → ℚ} {v : List X} {U : ℚ}

def raw (d : X → X → ℚ) (U : ℚ) (v : List X) (u : Batch X M) (i : Fin M) :=
  best d (U/(8*M)) v (u i)

open scoped Classical in
theorem raw_partitions (H : Scores d D) (hv : ∀ x, x ∈ v)
    (hu : 0 < U) (hm : 0 < M) {u : Batch X M} (h : ¬bad D ((U:ℝ)/(8*M)) u) :
    Partitions D U M (raw d U v u) := by
  let p := U/(8*(M:ℚ))
  have he : (p:ℝ) = (U:ℝ)/(8*M) := by simp [p]
  have hp : (0:ℝ) < p := by unfold p; positivity
  rw [← he] at h
  have ht (i : Fin M) : valid (u i) := by
    by_contra ht
    exact h (.inl ⟨i,ht⟩)
  refine ⟨?_,?_,?_⟩
  · intro i x y hc
    change best d p v (u i) x = best d p v (u i) y at hc
    have ha := pdist_tri D x (best d p v (u i) x) y
    rw [pdist_sym D (best d p v (u i) x) y,hc] at ha
    have hx := best_distance H hv hp.le (ht i) x
    rw [hc] at hx
    have hq : (p:ℝ)*M = (U:ℝ)/8 := by rw [he]; field_simp
    have hU : (0:ℝ) < U := by exact_mod_cast hu
    linarith [best_distance H hv hp.le (ht i) y]
  · intro x
    have hex : ∃ i, lead D p (u i) x := by
      by_contra! hh
      exact h (.inr (.inr ⟨x,hh⟩))
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,fun y hy => lead_const H hv hp.le hi (by rw [he]; exact hy)⟩
  intro i x
  rw [← he]
  apply le_trans (card_le_card (best_near H hv p (u i) x))
  by_contra! hh
  exact h (.inr (.inl ⟨i,x,mem_filter.mpr ⟨mem_univ _,ht i,hh.le⟩⟩))

private theorem prob_transfer {Ω : Type*} {K J : Fintype Ω} {F : Ω → Prop}
    (h : @prob Ω K F ≤ 1/2) : @prob Ω J F ≤ 1/2 := by
  rw [Subsingleton.elim J K]
  exact h

private theorem prob_param (K : Fintype (Batch X M)) {p : ℝ} (hp : 0 < p) {r : ℕ}
    (hr : 64*r ≤ M) (hn : 2*Fintype.card X ≤ 2^M)
    (hsize : 2*Fintype.card X*(2*M+1) ≤ 2^r) :
    @prob _ K (bad (M := M) D p) ≤ 1/2 := by
  have h := prob_bad D hp hr hn hsize
  exact prob_transfer h

structure Split (X : Type*) (M : ℕ) where
  colors : Fin M → X → X
  index : X → Fin M

variable [DecidableEq X]

def draw (d : X → X → ℚ) (U : ℚ) (v : List X) (hm : 0 < M)
    (u : Batch X M) : Option (Split X M) :=
  let q := raw d U v u
  if test d U q then
    some ⟨code v q,padIndex d (U/(8*M)) q hm⟩
  else none

theorem draw_spec (H : Scores d D) (hv : ∀ x, x ∈ v)
    {hm : 0 < M} {u : Batch X M} {z : Split X M} (hz : draw d U v hm u = some z) :
    Partitions D U M z.colors ∧
    (∀ x y, pdist D x y ≤ (U:ℝ)/(8*M) → z.colors (z.index x) y = z.colors (z.index x) x) ∧
    ∀ i x, z.colors i (z.colors i x) = z.colors i x := by
  simp only [draw] at hz
  split at hz
  · next ht =>
    obtain rfl := Option.some.inj hz
    exact ⟨code_partitions hv ((test_iff H _ _).mp ht),fun x y hy =>
      (label_eq hv _ _ _).mpr (padIndex_ok H hm ht x y hy),code_idem hv _⟩
  contradiction

theorem draw_half (H : Scores d D) (hv : ∀ x, x ∈ v)
    (hu : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (hm : 0 < 4096*k) :
    2 * mass (fun u => draw d U v hm u = none) ≤ Fintype.card (Batch X (4096*k)) := by
  let M := 4096*k
  have hh : prob (fun u => draw d U v hm u = none) ≤ 1/2 := by
    refine le_trans (prob_mono ?_) (prob_param (M := M) (D := D) inferInstance (p := (U:ℝ)/(8*M)) (by unfold M; positivity)
      (r := 64*k) (by unfold M; omega)
      (hn.trans (Nat.pow_le_pow_right (by decide) (by unfold M; omega))) (trial_size hk hn))
    intro u he
    by_contra h
    have ht := (test_iff H U _).mpr (raw_partitions H hv hu hm h)
    simp [draw,ht] at he
  have hp : (0:ℝ) < Fintype.card (Batch X M) := by exact_mod_cast Fintype.card_pos
  rw [prob,div_le_iff₀ hp] at hh
  change _ ≤ (Fintype.card (Batch X M):ℝ)
  linarith

theorem expected_cost (H : Scores d D) (hv : ∀ x, x ∈ v)
    (hu : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) (hm : 0 < 4096*k) :
    ∃ B : ℝ, HasSum (rejectPrefix (fun u => draw d U v hm u = none)) B ∧ B ≤ 2 :=
  expected_draws _ (draw_half H hv hu hk hn hm)

#print axioms draw_spec
#print axioms expected_cost
end KiwiLean.R412.Shifts.Exact
