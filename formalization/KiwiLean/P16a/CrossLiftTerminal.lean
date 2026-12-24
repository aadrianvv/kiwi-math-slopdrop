module

public import KiwiLean.P16a.CrossLiftBasic
public import KiwiLean.P16a.TerminalPack

/-! Lift the thinned supports of short, disjoint terminal objects back
to the original integers. -/
@[expose] public section
namespace KiwiLean.P16a.CrossLift
open Finset Bicycle Real
open scoped Nat.Prime

variable {n t X M : ℕ} {D : ℝ} {a b : ℕ → ℕ} {A : Finset ℕ}

/-- Counting the labels used by long objects leaves a positive fraction
whose cost is controlled by the average path length. -/
private lemma short_objects {C : Finset (Finset ℕ)} {S : ℕ}
    (hd : (C : Set (Finset ℕ)).PairwiseDisjoint id)
    (hs : ∀ B ∈ C, B ⊆ A) (ha : A.card ≤ 2*S+t)
    (ht : 10^7 ≤ t) (hc : t/4 ≤ 3*C.card) :
    ∃ E ⊆ C, t ≤ 1000*E.card ∧ ∀ B ∈ E, (B.card:ℝ) ≤ 1000*(1+(S:ℝ)/t) := by
  let E := C.filter fun B => t*B.card ≤ 1000*(t+S)
  let F := C.filter fun B => ¬ t*B.card ≤ 1000*(t+S)
  have he : E.card + F.card = C.card := card_filter_add_card_filter_not _
  have hf : F ⊆ C := filter_subset _ _
  have hsum : F.card * (1000*(t+S)) ≤ t*(2*S+t) := by
    calc
      _ = ∑ _B ∈ F, 1000*(t+S) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ F, t*B.card :=
        sum_le_sum fun B hB => (not_le.mp (mem_filter.mp hB).2).le
      _ = t*(F.biUnion id).card := by
        have hdf : (F : Set (Finset ℕ)).PairwiseDisjoint id :=
          fun _ h _ h' => hd (hf h) (hf h')
        rw [← mul_sum,card_biUnion hdf]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card (biUnion_subset.mpr
        (fun B hB => hs B (hf hB)) : F.biUnion id ⊆ A)).trans ha)
  have hsmall : 1000*F.card ≤ 2*t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t+S by omega)
    linarith only [hsum,Nat.zero_le (t*t)]
  refine ⟨E,filter_subset _ _,by omega,?_⟩
  intro B hB
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : (t:ℝ)*B.card ≤ 1000*(t+S:ℝ) := by exact_mod_cast (mem_filter.mp hB).2
  field_simp
  linarith

private lemma terminal_product (H : MiddleGraph A n X a b) {B : Finset ℕ} (hB : B ⊆ A)
    (hl : (B.filter fun i => a i = b i).card ≤ 2)
    (hn : (B.filter fun i => a i = b i).Nonempty) :
    ∃ U V : Finset ℕ, terminalSupport X a b B = U ∪ V ∧
      (∏ p ∈ U, p) ≤ n/(X+1) ∧ (∏ p ∈ V, p) ≤ n/(X+1) := by
  let T := B.filter fun i => a i = b i
  let P (i : ℕ) := i.primeFactors ∩ Nat.primesLE X
  have hp (i : ℕ) (hi : i ∈ T) : (∏ p ∈ P i, p) ≤ n/(X+1) :=
    H.terminal i (hB (mem_filter.mp hi).1) (mem_filter.mp hi).2
  change ∃ U V : Finset ℕ, T.biUnion P = U ∪ V ∧ _
  have ht := card_pos.mpr hn
  rcases (show T.card = 1 ∨ T.card = 2 from by unfold T; omega) with ht|ht
  · obtain ⟨i,hi⟩ := card_eq_one.mp ht
    have := hp i (by simp [hi])
    exact ⟨P i,P i,by simp [hi],this,this⟩
  obtain ⟨i,j,_,h⟩ := card_eq_two.mp ht
  exact ⟨P i,P j,by simp [h],hp i (by simp [h]),hp j (by simp [h])⟩

lemma terminal (H : MiddleGraph A n X a b)
    (hg : (vertices a b A).card + t/4 ≤ A.card)
    (ha : A.card ≤ 2*π n.sqrt + 4*(t/4))
    (ho : ∀ T ⊆ A, (∀ x ∈ T, a x ≠ b x) → T.card ≤ (vertices a b T).card)
    (ht : 10^7 ≤ t) (hx : π (n/X^2) ≤ M/4)
    (h₁ : CrossThin t X M D (fun P => ∃ U V : Finset ℕ, P = U ∪ V ∧
      (∏ p ∈ U, p) ≤ n/(X+1) ∧ (∏ p ∈ V, p) ≤ n/(X+1))) :
    ∃ F ⊆ A, (F.biUnion Nat.primeFactors).card + M/2 ≤ F.card ∧
      (F.card:ℝ) ≤ 10^12*(1+(π n.sqrt:ℝ)/t)*M*D := by
  obtain ⟨C,hc,hB,hgain⟩ := terminal_pack a b A ho
  obtain ⟨E,he,h₀,hshort⟩ := short_objects hc (fun B h => (hB B h).1)
    (S := π n.sqrt) (by omega) ht (by omega)
  let P := terminalSupport X a b
  have hp (B) (_ : B ∈ E) : P B ⊆ Nat.primesLE X :=
    biUnion_subset.mpr fun _ _ => inter_subset_right
  have hq (B) (hb : B ∈ E) : ∃ U V : Finset ℕ, P B = U ∪ V ∧
      (∏ p ∈ U, p) ≤ n/(X+1) ∧ (∏ p ∈ V, p) ≤ n/(X+1) := by
    obtain ⟨hb',hg',hl⟩ := hB B (he hb)
    apply terminal_product H hb' hl
    by_contra hn
    exact hg'.not_ge (ho B hb' fun i hi hie =>
      hn ⟨i,mem_filter.mpr ⟨hi,hie⟩⟩)
  obtain ⟨T,ht',hpay,hsize⟩ := h₁.apply E P h₀ hp hq
  have hsub := ht'.trans he
  have hd : (T : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun _ hi _ hj => hc (hsub hi) (hsub hj)
  let F := T.biUnion id
  have hF : F ⊆ A := biUnion_subset.mpr (fun B h => (hB B (hsub h)).1)
  have hc' : F.card = ∑ B ∈ T, B.card := card_biUnion hd
  refine ⟨F,hF,?_,?_⟩
  · have hverts : vertices a b F ⊆ T.biUnion (vertices a b) := by
      intro p hp
      obtain ⟨i,hi,h⟩ := (mem_vertices a b).mp hp
      obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨B,hb,(mem_vertices a b).mpr ⟨i,hi,h⟩⟩
    have hg' : ∑ B ∈ T, ((vertices a b B).card + 1) ≤ ∑ B ∈ T, B.card :=
      sum_le_sum fun B h => (hB B (hsub h)).2.1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← hc'] at hg'
    have hv : (vertices a b F).card ≤ ∑ B ∈ T, (vertices a b B).card :=
      (card_le_card hverts).trans card_biUnion_le
    have hp' : P F ⊆ T.biUnion P := by
      intro p hp
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hp
      obtain ⟨hi,heq⟩ := mem_filter.mp hi
      obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨B,hb,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,heq⟩,h⟩⟩
    have hs := support_bound H hF
    have := card_le_card hp'
    unfold P at this hpay
    omega
  · rw [hc',Nat.cast_sum]
    calc
      _ ≤ ∑ _B ∈ T, 1000*(1+(π n.sqrt:ℝ)/t) := sum_le_sum fun B hb => hshort B (ht' hb)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hsize
          (by positivity : 0 ≤ 1000*(1+(π n.sqrt:ℝ)/t))
        linarith only [this]

end KiwiLean.P16a.CrossLift
