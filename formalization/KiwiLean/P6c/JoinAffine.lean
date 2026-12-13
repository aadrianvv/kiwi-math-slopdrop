import KiwiLean.P6c.JoinConclusion
import KiwiLean.P6c.Structure

/-! Eventual upper bound and equality classification. Only nonvacuous attainment
needs a feasible example, not the structural statement about arbitrary posets. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a KiwiLean.P6c.Structure
open scoped Classical
noncomputable section

def lossCutoff (r K c : ℕ) :=
  let E := r*r + 6*K*K
  max E (loss r E * (c+1))

theorem loss_mono (r : ℕ) : Monotone (loss r) := by
  intro a b h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left (Nat.succ_le_succ h) _) _)

variable {V : Type} [Fintype V] [PartialOrder V] [DecidableEq V]

/-- Every center is either below all leaves or above them, and all
comparisons within the two blocks together form at most one oriented star. -/
def Pattern (C : Finset V) (c : ℕ) : Prop :=
  (∃ up : ↥C → Prop, Aligned C up) ∧ Full C ∧
  comparisonCount ↥C + comparisonCount ↥(Cᶜ) = c ∧
  comparisonCount ↥C * comparisonCount ↥(Cᶜ) = 0 ∧
  starComparisons ↥C ∧ starComparisons ↥(Cᶜ)

theorem of_core {C : Finset V} {r q K c : ℕ} (H : Core r q K C)
    (total : comparisonCount V = C.card*(Cᶜ).card+c)
    (large : lossCutoff r K c < (Cᶜ).card)
    (lower : C.card.factorial * (Cᶜ).card.factorial ≤ extensions V*(c+1)) :
    Pattern C c ∧ extensions V*(c+1) = C.card.factorial*(Cᶜ).card.factorial := by
  let X := univ.filter (fun y : ↥(Cᶜ) ↦ y.val ∉ good C)
  let up (i : ↥C) := ∃ y ∈ Cᶜ, y < i.val
  have al : Aligned C up := by
    intro i j
    refine ⟨?_,fun h ↦ ⟨j.val,j.property,h⟩⟩
    rintro h ⟨y,hy,hy'⟩
    rcases H.aligned i.val i.property with a|a
    · exact lt_asymm hy' (a y (mem_nbr.mpr ⟨hy,Or.inr hy'⟩))
    · exact lt_asymm h (a j.val (mem_nbr.mpr ⟨j.property,Or.inl h⟩))
  have cv : Covers C X := by
    intro i j hj
    have hg : j.val ∈ good C := by
      by_contra hn
      exact hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact (mem_nbr.mp ((good_spec hg).2.1 i.val i.property)).2
  have iso : Isolated X := by
    intro a b h
    exact ⟨mem_filter.mpr ⟨mem_univ _,fun ha ↦ (good_spec ha).2.2 b.val b.property (Or.inl h)⟩,
      mem_filter.mpr ⟨mem_univ _,fun hb ↦ (good_spec hb).2.2 a.val a.property (Or.inr h)⟩⟩
  have hx : X.card ≤ (good C)ᶜ.card := by
    have inc : X.image (fun i ↦ i.val) ⊆ (good C)ᶜ := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr (mem_filter.mp hj).2
    have hinj : Function.Injective (fun i : ↥(Cᶜ) ↦ i.val) := fun _ _ h ↦ Subtype.ext h
    simpa only [card_image_of_injective X hinj] using card_le_card inc
  have hE : X.card ≤ r*r + 6*K*K := by
    have hg := good_bound C
    have hid : C.card * Fintype.card V = C.card*C.card + C.card*(Cᶜ).card := by
      rw [← Nat.mul_add, card_add_card_compl]
    rw [total,hid,H.size_eq] at hg
    have hv : 3*(edges Cᶜ).card ≤ 6*K*K := by
      calc
        _ ≤ 3*(2*K*K) := Nat.mul_le_mul_left 3 H.sparse
        _ = _ := by ring
    omega
  unfold lossCutoff at large
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp large
  have lt : X.card < Fintype.card ↥(Cᶜ) := by
    rw [Fintype.card_coe]
    exact hE.trans_lt h₁
  have hgap : loss C.card X.card * (c+1) < Fintype.card ↥(Cᶜ) := by
    rw [Fintype.card_coe,H.size_eq]
    exact (Nat.mul_le_mul_right _ (loss_mono r hE)).trans_lt h₂
  obtain ⟨full,he,hz,hc,hl,eq⟩ := winner al cv iso lt total hgap lower
  exact ⟨⟨⟨up,al⟩,full,he,hz,hc,hl⟩,eq⟩

private theorem scale {n r p c : ℕ} (hr : r ≤ n)
    (lo : r.factorial*(n-r).factorial ≤ p*(c+1)) :
    n.factorial ≤ (c+1)*n^r*p := by
  have h : (n-r).factorial ≤ p*(c+1) := by
    calc
      _ = 1*(n-r).factorial := by simp
      _ ≤ r.factorial*(n-r).factorial := Nat.mul_le_mul_right _ (Nat.factorial_pos r)
      _ ≤ _ := lo
  calc
    _ = (n-r).factorial * n.descFactorial r := (Nat.factorial_mul_descFactorial hr).symm
    _ ≤ p*(c+1)*n^r := Nat.mul_le_mul h (Nat.descFactorial_le_pow n r)
    _ = _ := by ring

/-- All sufficiently large orders, not just maximizing ones. The comparison
parameter is m = r(n-r)+c, i.e. affine slope r and intercept c-r². -/
theorem affine_join (r c : ℕ) (hr : 0 < r) :
    ∃ n₀ : ℕ, ∀ (U : Type) [PartialOrder U] [DecidableEq U] [Fintype U],
      n₀ ≤ Fintype.card U →
      comparisonCount U = r*(Fintype.card U-r)+c →
      extensions U*(c+1) ≤ r.factorial*(Fintype.card U-r).factorial ∧
      (extensions U*(c+1) = r.factorial*(Fintype.card U-r).factorial ↔
        ∃ C : Finset U, C.card = r ∧ Pattern C c) := by
  obtain ⟨B,K,n₀,_,_,extractH⟩ := affine_structure r (c+1)
    (r : ℚ) ((c : ℚ)-(r : ℚ)*r) hr (by linarith)
  refine ⟨max n₀ (r+lossCutoff r K c+1),?_⟩
  intro U _ _ _ hn hm
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hnr : r ≤ Fintype.card U := by omega
  have hN (C : Finset U) (hc : C.card = r) : (Cᶜ).card = Fintype.card U-r := by
    have h := card_add_card_compl C
    omega
  have hq : (comparisonCount U : ℚ) =
      (r : ℚ)*Fintype.card U + ((c : ℚ)-(r : ℚ)*r) := by
    have he : comparisonCount U + r*r = r*Fintype.card U + c := by
      rw [hm,add_right_comm,← Nat.mul_add,Nat.sub_add_cancel hnr]
    have he' : (comparisonCount U : ℚ) + (r : ℚ)*r = (r : ℚ)*Fintype.card U + c := by
      exact_mod_cast he
    linarith
  have win (lo : r.factorial*(Fintype.card U-r).factorial ≤ extensions U*(c+1)) :
      extensions U*(c+1) = r.factorial*(Fintype.card U-r).factorial ∧
      ∃ C : Finset U, C.card = r ∧ Pattern C c := by
    obtain ⟨q,C,_,_,core⟩ := extractH U hn₀ hq (scale hnr lo)
    have hc := core.size_eq
    have hl := hN C hc
    obtain ⟨pat,eq⟩ := of_core (c := c) core (by rw [hc,hl]; exact hm)
      (by omega) (by rw [hc,hl]; exact lo)
    rw [hc,hl] at eq
    exact ⟨eq,C,hc,pat⟩
  refine ⟨?_,fun h ↦ (win h.ge).2,?_⟩
  · by_contra! h
    exact h.ne (win h.le).1.symm
  · rintro ⟨C,hc,⟨up,al⟩,full,he,hz,h₁,h₂⟩
    have cv : Covers C ∅ := fun i j _ ↦ full i j
    have hl := hN C hc
    have hlt : (∅ : Finset ↥(Cᶜ)).card < Fintype.card ↥(Cᶜ) := by
      rw [Fintype.card_coe,card_empty]; omega
    have eq := attains al cv hlt full he hz h₁ h₂
    rwa [hc,hl] at eq

#print axioms of_core
#print axioms affine_join

end
end KiwiLean.P6c.Join
