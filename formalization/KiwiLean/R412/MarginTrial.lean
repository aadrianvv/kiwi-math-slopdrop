import KiwiLean.R412.SparsePartition

/-!
# R412: the padding probability, uniformly over ties

A coarse winner's four-level boost gives a *strict* lead by more
than two levels over every competitor. The counting argument for this
event uses the same injection as TrialProbability. Thus the probability
estimate works for any rule that produces a maximizing center, in
particular first among an input list, without computing a choice.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts.Exact
open PrivateGrid

variable {X : Type*} [Fintype X] {M r : ℕ} (D : PseudoMetricSpace X) {p : ℝ}

def lead (p : ℝ) (u : Trial X M) (x : X) :=
  ∃ b, ∀ c, c ≠ b → score D p u x c + 2*p < score D p u x b

lemma boost_lead (hp : 0 < p) {u : Trial X M} (h : valid u) (x : X) :
    lead D p (boostWinner D p x u) x := by
  refine ⟨winner D p u x,fun c hc => ?_⟩
  unfold boostWinner
  rw [promoted D p h (mem_singleton_self _),unchanged D p (by simpa using hc)]
  linarith [winner_max D p u x c]

theorem valid_to_lead (hp : 0 < p) (x : X) (M : ℕ) :
    mass (valid (X := X) (M := M)) ≤ 16 * mass (fun u : Trial X M => lead D p u x) := by
  let enc (u : Trial X M) := (boostWinner D p x u,residue (u (winner D p u x)))
  let S := univ.filter (valid (X := X) (M := M))
  let P := univ.filter (fun u : Trial X M => lead D p u x)
  have inj : Set.InjOn enc S := by
    intro u hu v hv hh
    have hu' := (boost_padding D hp (mem_filter.mp hu).2 x).2
    have hv' := (boost_padding D hp (mem_filter.mp hv).2 x).2
    have he : boostWinner D p x u = boostWinner D p x v := congrArg Prod.fst hh
    have hw : winner D p u x = winner D p v x := by rw [← hu',he,hv']
    have hr : residue (u (winner D p u x)) = residue (v (winner D p v x)) := congrArg Prod.snd hh
    unfold boostWinner at he
    rw [hw] at he hr
    exact recover he (by simpa using hr)
  have hs : Set.MapsTo enc S (↑(P ×ˢ (univ : Finset (Fin 16))) : Set _) := by
    intro u hu
    change enc u ∈ P ×ˢ (univ : Finset (Fin 16))
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,boost_lead D hp
      (mem_filter.mp hu).2 x⟩,mem_univ _⟩
  have hle := card_le_card_of_injOn enc hs inj
  rw [card_product,card_univ,Fintype.card_fin,mul_comm] at hle
  change (S.card:ℝ) ≤ 16*(P.card:ℝ)
  exact_mod_cast hle

theorem prob_no_lead (hp : 0 < p) (x : X) (hn : 2*Fintype.card X ≤ 2^M) :
    prob (fun u : Trial X M => ¬lead D p u x) ≤ 31/32 := by
  have hu := prob_invalid (X := X) M
  rw [prob_not] at hu
  have hn' : Fintype.card X / (2:ℝ)^M ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn
  have hprob : prob (valid (X := X) (M := M)) ≤
      16 * prob (fun u : Trial X M => lead D p u x) := by
    rw [prob,prob,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (valid_to_lead D hp x M) (by positivity)
  rw [prob_not]
  linarith


def bad (p : ℝ) (u : Batch X M) : Prop :=
  (∃ i, ¬ valid (u i)) ∨
    (∃ i, ∃ x, u i ∈ crowd D p x M) ∨ ∃ x, ∀ i, ¬lead D p (u i) x

theorem prob_missing_lead (hp : 0 < p) (hr : 64*r ≤ M)
    (hn : 2*Fintype.card X ≤ 2^M) :
    prob (fun u : Batch X M => ∃ x, ∀ i, ¬lead D p (u i) x) ≤
      Fintype.card X / (2:ℝ)^r := by
  rw [div_eq_mul_one_div]
  refine union_estimate (fun x (u : Batch X M) => ∀ i, ¬lead D p (u i) x) ?_
  intro x
  rw [prob_all (fun v : Trial X M => ¬lead D p v x),Fintype.card_fin]
  calc
    _ ≤ ((31:ℝ)/32)^M := pow_le_pow_left₀ (prob_nonneg _) (prob_no_lead D hp x hn) _
    _ ≤ ((31:ℝ)/32)^(64*r) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ ≤ _ := by
      rw [pow_mul,← one_pow (M := ℝ) r,← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem prob_bad (hp : 0 < p) (hr : 64*r ≤ M)
    (hn : 2*Fintype.card X ≤ 2^M) (hsize : 2*Fintype.card X*(2*M+1) ≤ 2^r) :
    prob (bad (M := M) D p) ≤ 1/2 := by
  unfold bad
  refine (prob_or _ _).trans ?_
  have h₀ := prob_invalid_batch (X := X) hr
  have h₁ := prob_crowded_batch D hp hr
  have h₂ := prob_missing_lead D hp hr hn
  have h₃ := (prob_or _ _).trans (add_le_add h₁ h₂)
  apply (add_le_add h₀ h₃).trans
  have hh : 2*(Fintype.card X:ℝ)*(2*M+1) ≤ 2^r := by exact_mod_cast hsize
  field_simp
  linarith


#print axioms prob_bad
end KiwiLean.R412.Shifts.Exact
