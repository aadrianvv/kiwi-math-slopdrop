import KiwiLean.P6b.ExactInternalWitness

/-! No optimization assumptions on the ordering of the size list are
needed. For every fitted partition with no missing cross edge, compare
against an actual internal-star order on its own classes. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V] {k K : ℕ} {p α ε : ℝ} {c : V → Fin k}

private theorem internal_data {G : SimpleGraph V} (hc : Fits p G c α K ε)
    (hd : missingCount G c = 0) :
    (∀ i, 0 < sizes c i) ∧ (∃ i, internalCount G c + 1 ≤ sizes c i) ∧
    crossCount (sizes c) + internalCount G c = targetEdges p (Fintype.card V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun i ↦ Nat.zero_lt_of_lt (hc.roomy i),⟨c v,?_⟩,?_⟩
  · have hh := hc.roomy (c v)
    omega
  · have he := cross_balance G c
    rw [hc.edges,hd,add_zero] at he
    exact he.symm

variable [DecidableEq V] [PartialOrder V]

theorem internal_maximum_of_fits (hopt : fPlus (Fintype.card V) (1-p) ≤ extensions V)
    (hc : Fits p (compGraph V) c α K ε) (hd : missingCount (compGraph V) c = 0) :
    Joined c ∧ UpperStar c ∧ (∃ i, internalCount (compGraph V) c + 1 ≤ sizes c i) ∧
    (extensions V:ℝ) = (∏ i, ((sizes c i).factorial:ℝ))/((internalCount (compGraph V) c:ℝ)+1) := by
  obtain ⟨hs,⟨i,hi⟩,he⟩ := internal_data hc hd
  let _ : Nonempty (Fin k) := ⟨i⟩
  have hj := joined_of_internal c hd (fun a ↦ by have hh := hc.roomy a; omega)
  obtain ⟨hu,hiff⟩ := joined_upper c hs hj
  obtain ⟨u,hr,hv⟩ := (internal_candidates c hs hi).1
  rw [he] at hr
  have hl : u ≤ fPlus (Fintype.card V) (1-p) :=
    le_csSup (bounded_extensions _ _) ⟨_,hr,targetEdges_lower _ _⟩
  have heq := hu.antisymm (hv.symm.trans_le (Nat.mul_le_mul_right _ (hl.trans hopt)))
  refine ⟨hj,hiff.mp heq,⟨i,hi⟩,(eq_div_iff (by positivity)).mpr ?_⟩
  exact_mod_cast heq

theorem internal_minimum_of_fits (hp : 0 ≤ p) (hopt : extensions V ≤ fMinus (Fintype.card V) p)
    (hc : Fits p (compGraph V)ᶜ c α K ε) (hd : missingCount (compGraph V)ᶜ c = 0) :
    LowerStar c ∧ (∃ i, internalCount (compGraph V)ᶜ c + 1 ≤ sizes c i) ∧
    (extensions V:ℝ) = ((internalCount (compGraph V)ᶜ c:ℝ)+1) *
      chainBase (sizes c) (Fintype.card V) := by
  obtain ⟨hs,⟨i,hi⟩,he⟩ := internal_data hc hd
  let _ : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨hl,hiff⟩ := parallel_lower c hs hd
  obtain ⟨l,hr,hv⟩ := (internal_candidates c hs hi).2
  rw [he] at hr
  have hu : fMinus (Fintype.card V) p ≤ l := Nat.sInf_le ⟨_,hr,complementary_le hp _⟩
  have heq := ((Nat.mul_le_mul_right _ (hopt.trans hu)).trans_eq hv).antisymm hl
  have hF : 0 < ∏ a, ((sizes c a).factorial:ℝ) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨hiff.mp heq,⟨i,hi⟩,?_⟩
  rw [chainBase,← mul_div_assoc,eq_div_iff hF.ne']
  exact_mod_cast heq

#print axioms internal_maximum_of_fits
#print axioms internal_minimum_of_fits
end
end KiwiLean.P6b.Exact
