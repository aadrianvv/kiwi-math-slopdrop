import KiwiLean.R412.ForestPayment
import KiwiLean.R412.BucketUnion

/-!
# R412 §8: selecting a tree under the observed crowd bound

For one anchor, each ancestor vertex in each candidate forest is
exceptional or belongs to one of the tested weighted buckets. A ticket
records the trees which assigned the vertex to a fixed test. Weight
bounds are upper bounds: all-anchor weights may be used for one anchor.
The selected tree pays for the actual first-visit order in the bin.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Tuples

variable {X I A Ω : Type*} [Fintype X] [Fintype I] [Fintype A]
    {w : A → X → ℝ} {R : A → Ω → X → X → Prop} {σ : Ω} {B : ℝ} {M : ℕ}

def hits (tickets : A → X → Finset I) (R : A → Ω → X → X → Prop)
    (σ : Ω) (a : A) (z : X) (i : I) :=
  univ.filter fun x => i ∈ tickets a x ∧ R a σ z x

variable (tickets : A → X → Finset I)

omit [Fintype A] in
theorem bucket_payment (hw : ∀ a x, ((tickets a x).card : ℝ) ≤ Fintype.card I * w a x)
    (hσ : ¬overload w R B σ) (a : A) (z : X) :
    ∑ i, ((hits tickets R σ a z i).card : ℝ) ≤ Fintype.card I * B := by
  have hh : bucket (w a) (R a) σ z ≤ B := le_of_not_ge fun h => hσ ⟨a,z,h⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card I)))
  unfold hits bucket
  simp only [← sum_boole]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : R a σ z x
  · simpa [hx,sum_boole] using hw a x
  · simp [hx]

variable (anc bad : I → Finset X) (leaders : A → Finset X)

def Covered (R : A → Ω → X → X → Prop) (σ : Ω) : Prop :=
  ∀ i x, x ∈ anc i → x ∈ bad i ∨
    ∃ a, i ∈ tickets a x ∧ ∃ z ∈ leaders a, R a σ z x

omit [Fintype I] in
theorem Covered.count (hc : Covered tickets anc bad leaders R σ) (i : I) :
    ((anc i).card : ℝ) ≤ (bad i).card +
      ∑ a, ∑ z ∈ leaders a, ((hits tickets R σ a z i).card : ℝ) := by
  have hh : anc i ⊆ bad i ∪ univ.biUnion (fun a =>
      (leaders a).biUnion fun z => hits tickets R σ a z i) := by
    intro x hx
    rcases hc i x hx with hb|⟨a,ht,z,hz,hr⟩
    · exact mem_union_left _ hb
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr
      ⟨z,hz,mem_filter.mpr ⟨mem_univ _,ht,hr⟩⟩⟩)
  have he : (anc i).card ≤ (bad i).card + ∑ a, ∑ z ∈ leaders a,
      (hits tickets R σ a z i).card := by
    exact ((card_le_card hh).trans (card_union_le _ _)).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)) _)
  exact_mod_cast he

theorem Covered.average (hc : Covered tickets anc bad leaders R σ) (hB : 0 ≤ B)
    (hw : ∀ a x, ((tickets a x).card : ℝ) ≤ Fintype.card I * w a x)
    (hσ : ¬overload w R B σ) (hM : ∀ a, (leaders a).card ≤ M)
    {E : ℝ} (hb : ∑ i, ((bad i).card : ℝ) ≤ Fintype.card I * E) :
    ∑ i, ((anc i).card : ℝ) ≤ Fintype.card I * (E + Fintype.card A * M * B) := by
  apply le_trans (sum_le_sum (s := univ) fun i _ => hc.count _ _ _ _ i)
  rw [sum_add_distrib,sum_comm,mul_add]
  refine add_le_add hb ?_
  calc
    _ ≤ ∑ _a : A, (M : ℝ) * (Fintype.card I * B) := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      apply le_trans (sum_le_sum (s := leaders a) fun z _ => bucket_payment tickets hw hσ a z)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM a)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem order_of_buckets [Nonempty I] [DecidableEq X] {G : SimpleGraph X} {a : X}
    {S : Finset X} (hg : G.Connected) (hF : ∀ i, Forest G a (anc i) S)
    (hc : Covered tickets anc bad leaders R σ) (hB : 0 ≤ B)
    (hw : ∀ a x, ((tickets a x).card : ℝ) ≤ Fintype.card I * w a x)
    (hσ : ¬overload w R B σ) (hM : ∀ a, (leaders a).card ≤ M)
    {E : ℝ} (hb : ∑ i, ((bad i).card : ℝ) ≤ Fintype.card I * E) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      variation G l ≤ 4*(E + Fintype.card A * M * B) := by
  have hh := hc.average tickets anc bad leaders hB hw hσ hM hb
  have he : ∑ i, ((anc i).card : ℝ) ≤ ∑ _i : I, (E + Fintype.card A * (M : ℝ) * B) := by
    rwa [sum_const,card_univ,nsmul_eq_mul]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty he
  obtain ⟨l,hl,hm,hv⟩ := (hF i).order hg
  exact ⟨l,hl,hm,by linarith⟩

end KiwiLean.R412.Routing
