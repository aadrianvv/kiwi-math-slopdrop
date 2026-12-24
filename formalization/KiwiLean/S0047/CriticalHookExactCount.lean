import KiwiLean.S0047.CriticalHookArmBudget
import KiwiLean.S0047.CriticalHookGrowth

/-! The finite trace budget counts the true self-conjugate subshapes at each
missing area r<m. There are no assumed arm-vector enumerations: the exact
prefix mass comes from the actual deleted cells and different retained shapes
have different arm vectors. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

abbrev SelfAt (m r : ℕ) := {p : Level m r // p.val.transpose=p.val}

theorem missing_lt {m r : ℕ} (hr : r < m) (p : SelfAt m r) :
    armSlots m - innerDepth p.val.val < armSlots m := by
  let μ:=p.val.val
  have K:=retained_corner_count m μ
  have R : (deleted m μ).card=r := p.val.property.2
  have P : 0 < (corners m ∩ μ.cells).card := by omega
  obtain ⟨⟨i,j⟩,h⟩:=Finset.card_pos.mp P
  have bottom : (0,0)∈μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (Finset.mem_inter.mp h).2
  have D:= (diag_iff_below μ 0).mp bottom
  have H := innerDepth_bound p.val.property.1
  change innerDepth μ ≤ armSlots m at H
  change armSlots m-innerDepth μ < armSlots m
  omega

def missingIndex {m r : ℕ} (hr : r < m) (p : SelfAt m r) : Fin (armSlots m) :=
  ⟨armSlots m-innerDepth p.val.val, missing_lt hr p⟩

abbrev ArmFiber {m r : ℕ} (hr : r < m) (c : Fin (armSlots m)) := {p : SelfAt m r // missingIndex hr p=c}

theorem fibre_data {m r : ℕ} {hr : r < m} {c : Fin (armSlots m)} (p : ArmFiber hr c) :
    innerDepth p.val.val.val = armSlots m-c.val ∧
    diagonalCost m c.val + 2*(∑i : Fin (armSlots m-c.val),armDrop m p.val.val.val i)=r := by
  have E : armSlots m-innerDepth p.val.val.val=c.val := congrArg Fin.val p.property
  have K := innerDepth_bound p.val.val.property.1
  have D : innerDepth p.val.val.val=armSlots m-c.val := by omega
  refine ⟨D,?_⟩
  have H:=head_cost_exact p.val.val.property.1 p.val.property
  rw [E,D,p.val.val.property.2] at H
  rwa [Fin.sum_univ_eq_sum_range]

def exactColours {k u : ℕ} (f : Fin k → ℕ) (h : ∑i,f i=u) : Sym (Fin k) u := by
  refine ⟨∑i,Multiset.replicate (f i) i,?_⟩
  simpa only [Multiset.card_sum,Multiset.card_replicate] using h

theorem exactColours_read {k u : ℕ} (f : Fin k → ℕ) (h : ∑i,f i=u) (i : Fin k) :
    (exactColours f h).val.count i=f i := by
  classical
  simp [exactColours,Multiset.count_sum',Multiset.count_replicate]

def fibreBag {m r : ℕ} {hr : r < m} {c : Fin (armSlots m)} (p : ArmFiber hr c) :
    Sym (Fin (armSlots m-c.val)) ((r-diagonalCost m c.val)/2) := by
  apply exactColours (fun i=>armDrop m p.val.val.val i)
  have := (fibre_data p).2
  omega

theorem fibreBag_injective {m r : ℕ} {hr : r < m} (c : Fin (armSlots m)) :
    Function.Injective (@fibreBag m r hr c) := by
  intro p q eq
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply arm_code_injective p.val.val.property.1 q.val.val.property.1 p.val.property q.val.property
  intro i
  by_cases small : i.val < armSlots m-c.val
  · let j : Fin (armSlots m-c.val) := ⟨i.val,small⟩
    have read (z : ArmFiber hr c) : (fibreBag z).val.count j=armDrop m z.val.val.val i :=
      exactColours_read _ _ j
    exact (read p).symm.trans ((congrArg (fun z : Sym (Fin (armSlots m-c.val)) ((r-diagonalCost m c.val)/2)=>z.val.count j) eq).trans (read q))
  · have P:= (fibre_data p).1
    have Q:= (fibre_data q).1
    rw [armDrop_tail (by omega : innerDepth p.val.val.val ≤ i.val),
        armDrop_tail (by omega : innerDepth q.val.val.val ≤ i.val)]

def budgetTerm (m r c : ℕ) : ℕ :=
  let e:=diagonalCost m c
  let u:=(r-e)/2
  if e≤r ∧ (r-e)%2=0 then (armSlots m-c-1+u).choose u else 0

theorem fibre_count {m r : ℕ} (hr : r < m) (c : Fin (armSlots m)) :
    Fintype.card (ArmFiber hr c) ≤ budgetTerm m r c := by
  classical
  unfold budgetTerm
  dsimp only
  split
  next hg=>
    have H:=Fintype.card_le_of_injective _ (fibreBag_injective (hr:=hr) c)
    rw [Sym.card_sym_eq_choose,Fintype.card_fin] at H
    have t : armSlots m-c.val+(r-diagonalCost m c.val)/2-1 =
        armSlots m-c.val-1+(r-diagonalCost m c.val)/2 := by have := c.isLt;omega
    rwa [t] at H
  next hg=>
    have F (p : ArmFiber hr c) : False := by
      have K:=(fibre_data p).2
      apply hg
      exact ⟨by omega,by omega⟩
    have : IsEmpty (ArmFiber hr c) := ⟨F⟩
    simp

lemma list_mass (f : ℕ → ℕ) (d : ℕ) : ((List.range d).map f).sum=∑i∈Finset.range d,f i := by
  induction d with
  | zero=>simp
  | succ k ih=>simp [List.range_succ,Finset.sum_range_succ,ih]

theorem exact_self_count {m r : ℕ} (hr : r < m) : Fintype.card (SelfAt m r) ≤ armBudget m r := by
  classical
  calc
    _ = ∑c : Fin (armSlots m),Fintype.card (ArmFiber hr c) := by
      simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.sigmaFiberEquiv (@missingIndex m r hr))).symm
    _ ≤ ∑c : Fin (armSlots m),budgetTerm m r c := Finset.sum_le_sum (fun c _=>fibre_count hr c)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (list_mass (budgetTerm m r) (armSlots m)).symm

#print axioms fibreBag_injective
#print axioms exact_self_count
end
end KiwiLean.S0047.CriticalHook
