import KiwiLean.S0047.CriticalHookArms
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Nat.Choose.Bounds

/-! The global arm bound for the actual self-conjugate subshapes in the
critical-hook trace. Missing area is less than m. An injective stars-and-bars
code proves the global binomial estimate; this is not a bound for unrestricted
partitions or an assumed envelope on the number of shapes. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def armSlots (m : ℕ) := (m+1)/2
def armBudgetAll (m : ℕ) := (m-1+armSlots m)/2
def ShortSelf (m : ℕ) := {μ : YoungDiagram // μ≤staircase m ∧ μ.transpose=μ ∧ (deleted m μ).card < m}

theorem diagonalDeleted_bound {m : ℕ} (μ : YoungDiagram) :
    (diagonalDeleted m μ).card ≤ armSlots m := by
  let f (z : ↥(diagonalDeleted m μ)) : Fin (armSlots m) := by
    rcases z with ⟨⟨i,j⟩,hz⟩
    refine ⟨i,?_⟩
    have old := (Finset.mem_filter.mp hz).1
    have eq : i=j := (Finset.mem_filter.mp hz).2
    have d := (Finset.mem_sdiff.mp old).1
    have H : i+j < m := mem_staircase.mp d
    unfold armSlots
    omega
  have I : Function.Injective f := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ E
    apply Subtype.ext
    have V : i=k := congrArg Fin.val E
    have X : i=j := (Finset.mem_filter.mp a).2
    have Y : k=l := (Finset.mem_filter.mp b).2
    exact Prod.ext V (by change j=l;omega)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f I

theorem short_arm_budget {m : ℕ} (p : ShortSelf m) :
    (∑i : Fin (armSlots m), armDrop m p.val i) ≤ armBudgetAll m := by
  have H := total_arm_decrease (m:=m) p.property.2.1
  have K := diagonalDeleted_bound (m:=m) p.val
  have L := p.property.2.2
  unfold armBudgetAll armSlots at *
  omega

/-- Add a new slack colour so all arm lists have the *same* cardinality. -/
def coloured {d S : ℕ} (f : Fin d → ℕ) (h : ∑i,f i ≤ S) : Sym (Option (Fin d)) S := by
  refine ⟨Multiset.replicate (S-∑i,f i) none + ∑i,Multiset.replicate (f i) (some i),?_⟩
  simp only [Multiset.card_add,Multiset.card_replicate,Multiset.card_sum]
  omega

theorem colour_reads {d S : ℕ} (f : Fin d → ℕ) (h : ∑i,f i ≤ S) (i : Fin d) :
    ((coloured f h).val.count (some i)) = f i := by
  classical
  simp [coloured,Multiset.count_sum',Multiset.count_replicate]

def bag {m : ℕ} (p : ShortSelf m) : Sym (Option (Fin (armSlots m))) (armBudgetAll m) :=
  coloured (fun i=>armDrop m p.val i) (short_arm_budget p)

theorem bag_injective (m : ℕ) : Function.Injective (@bag m) := by
  intro p q eq
  apply Subtype.ext
  apply arm_code_injective p.property.1 q.property.1 p.property.2.1 q.property.2.1
  intro i
  have E := congrArg (fun z : Sym (Option (Fin (armSlots m))) (armBudgetAll m)=>z.val.count (some i)) eq
  exact (colour_reads (fun j : Fin (armSlots m)=>armDrop m p.val j) (short_arm_budget p) i).symm.trans
    (E.trans (colour_reads (fun j : Fin (armSlots m)=>armDrop m q.val j) (short_arm_budget q) i))

theorem short_self_count (m : ℕ) :
    Nat.card (ShortSelf m) ≤ (armSlots m+armBudgetAll m).choose (armBudgetAll m) := by
  classical
  have B := Nat.card_le_card_of_injective _ (bag_injective m)
  calc
    _ ≤ Nat.card (Sym (Option (Fin (armSlots m))) (armBudgetAll m)) := B
    _ = _ := by
      rw [Sym.natCard_sym_eq_choose,Nat.card_eq_fintype_card]
      simp only [Fintype.card_option,Fintype.card_fin]
      rw [show armSlots m+1+armBudgetAll m-1=armSlots m+armBudgetAll m by omega]

theorem short_self_power (m : ℕ) : Nat.card (ShortSelf m) ≤ 2^(armSlots m+armBudgetAll m) :=
  (short_self_count m).trans (Nat.choose_le_two_pow _ _)

/-- Once the two genuine character estimates are supplied, the quartic trace
bound is a consequence of the actual number of self-conjugate shapes. -/
theorem quartic_trace_reduction {m t h : ℕ} (hm : 1 ≤ m)
    (traceSum : t ≤ Nat.card (ShortSelf m)*h)
    (dimensions : h^2 ≤ 2^(m-1)*(m-1).factorial) :
    t^4 ≤ 2^(7*m)*((m-1).factorial)^2 := by
  have A := traceSum.trans (Nat.mul_le_mul_right h (short_self_power m))
  have C : 4*(armSlots m+armBudgetAll m)+2*(m-1) ≤ 7*m := by
    unfold armSlots armBudgetAll
    unfold armSlots
    omega
  calc
    _ ≤ (2^(armSlots m+armBudgetAll m)*h)^4 := Nat.pow_le_pow_left A 4
    _ = (2^(armSlots m+armBudgetAll m))^4 * (h^2)^2 := by ring
    _ ≤ (2^(armSlots m+armBudgetAll m))^4 * (2^(m-1)*(m-1).factorial)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dimensions 2)
    _ = 2^(4*(armSlots m+armBudgetAll m)+2*(m-1))*((m-1).factorial)^2 := by
      rw [pow_add,mul_pow,←pow_mul,←pow_mul]
      ring_nf
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) C)

#print axioms short_self_count
#print axioms quartic_trace_reduction
end
end KiwiLean.S0047.CriticalHook
