module

public import KiwiLean.P16a.SharpPermutationCount

/-! Four independent pairs of permutations and the union bound on all
witnesses to a small-support excess. -/
@[expose] public section
namespace KiwiLean.P16a.Sharp
open Finset
noncomputable section

abbrev Table (α : Type) := Fin 4 → Equiv.Perm α × Equiv.Perm α

variable {α : Type} [Fintype α] [DecidableEq α]

def event (S D E : Finset α) : Finset (Table α) :=
  Fintype.piFinset (fun _ => hit D S ×ˢ hit E S)

private lemma event_card (S D E : Finset α) (hn : 0 < Fintype.card α) :
    ((event S D E).card : ℝ) ≤ (Fintype.card (Table α) : ℝ) *
      (((S.card.choose D.card : ℝ) / (Fintype.card α).choose D.card) *
        ((S.card:ℝ) / Fintype.card α)^E.card)^4 := by
  have he : Fintype.card (Table α) = (Fintype.card (Equiv.Perm α) *
      Fintype.card (Equiv.Perm α))^4 := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  have hc : ((S.card.choose E.card : ℝ) / (Fintype.card α).choose E.card) ≤
      ((S.card:ℝ) / Fintype.card α)^E.card := by
    rw [div_le_iff₀' (Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ E)))]
    exact Random.choose_ratio (card_le_univ S) hn _
  rw [event,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,card_product,
    Nat.cast_pow, Nat.cast_mul,hit_count,hit_count,he,Nat.cast_pow,Nat.cast_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)

def cost (N t s e : ℕ) : ℝ :=
  let d := s+1-e
  (N.choose s : ℝ) * N.choose d * t.choose e * (((s.choose d : ℝ) / N.choose d) *
    ((s:ℝ)/N)^e)^4

def fixed (Q : Finset α) (s e : ℕ) : Finset (Table α) :=
  (univ.powersetCard s).biUnion fun S =>
    (univ.powersetCard (s+1-e)).biUnion fun D =>
      (Q.powersetCard e).biUnion fun E => event S D E

private lemma union_bound {β γ : Type} [DecidableEq γ] (I : Finset β) (E : β → Finset γ)
    (f : β → ℝ) (hf : ∀ i ∈ I, ((E i).card : ℝ) ≤ f i) :
    ((I.biUnion E).card : ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum hf)
  exact_mod_cast (card_biUnion_le (s := I) (t := E))

omit [Fintype α] [DecidableEq α] in
private lemma union_subsets {γ : Type} [DecidableEq γ] (I : Finset α) (d : ℕ)
    (E : Finset α → Finset γ) (v : ℝ)
    (hv : ∀ D ∈ I.powersetCard d, ((E D).card : ℝ) ≤ v) :
    (((I.powersetCard d).biUnion E).card : ℝ) ≤ I.card.choose d * v := by
  rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  exact union_bound _ _ _ hv

private lemma fixed_card (Q : Finset α) (s e : ℕ) (hn : 0 < Fintype.card α) :
    ((fixed Q s e).card : ℝ) ≤
      Fintype.card (Table α) * cost (Fintype.card α) Q.card s e := by
  let d := s+1-e
  let N := Fintype.card α
  let v : ℝ := Fintype.card (Table α) * (((s.choose d : ℝ) / N.choose d) * ((s:ℝ)/N)^e)^4
  suffices hh : ((fixed Q s e).card : ℝ) ≤
      (univ : Finset α).card.choose s *
        ((univ : Finset α).card.choose d * (Q.card.choose e * v)) by
    rw [card_univ] at hh
    refine hh.trans_eq ?_
    unfold cost v N d
    ring
  unfold fixed
  refine union_subsets _ _ _ _ fun S hS => ?_
  refine union_subsets _ _ _ _ fun D hD => ?_
  refine union_subsets _ _ _ _ fun E hE => ?_
  have h := event_card S D E hn
  rw [(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hD).2,(mem_powersetCard.mp hE).2] at h
  exact h

theorem avoid (Q : Finset α) (L : ℕ) (hn : 0 < Fintype.card α)
    (hsum : (∑ s ∈ range (L+1), ∑ e ∈ Icc 1 (min s Q.card),
      cost (Fintype.card α) Q.card s e) < 1) :
    ∃ T : Table α, ∀ s ∈ range (L+1), ∀ e ∈ Icc 1 (min s Q.card), T ∉ fixed Q s e := by
  let U (s : ℕ) := (Icc 1 (min s Q.card)).biUnion (fixed Q s)
  have hc : ((range (L+1)).biUnion U).card < (univ : Finset (Table α)).card := by
    rw [card_univ]
    apply (Nat.cast_lt (α := ℝ)).mp
    have hh := mul_lt_mul_of_pos_left hsum
      (Nat.cast_pos.mpr (Fintype.card_pos (α := Table α)) : 0 < (Fintype.card (Table α):ℝ))
    rw [mul_one,mul_sum] at hh
    refine lt_of_le_of_lt (union_bound _ _ _ ?_) hh
    intro s _
    rw [mul_sum]
    exact union_bound _ _ _ fun e _ => fixed_card Q s e hn
  obtain ⟨T,_,ht⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨T,fun s hs e he h => ht (mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨e,he,h⟩⟩)⟩

end
end KiwiLean.P16a.Sharp
