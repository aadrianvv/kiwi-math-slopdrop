module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Atoms
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L] [Lattice L] [OrderBot L] [DecidableLE L]

noncomputable def intervalAtoms (a b : L) : Finset L :=
  @Finset.filter L (fun x => a ⋖ x ∧ x ≤ b) (Classical.decPred _) univ

noncomputable def crosscut (a b : L) : ℤ :=
  ∑ s ∈ (intervalAtoms a b).powerset,
    if a ⊔ s.sup id = b then (-1 : ℤ)^s.card else 0

omit [DecidableEq L] [OrderBot L] [DecidableLE L] in
theorem mem_intervalAtoms {a b x : L} :
    x ∈ intervalAtoms a b ↔ a ⋖ x ∧ x ≤ b := by
  classical
  simp [intervalAtoms]

theorem crosscut_lower (a z : L) :
    (∑ b ∈ univ.filter (· ≤ z), crosscut a b) = if a = z then 1 else 0 := by
  classical
  by_cases haz : a ≤ z
  · have hs (s : Finset L) (h : s ∈ (intervalAtoms a z).powerset) :
        a ⊔ s.sup id ≤ z := sup_le haz (Finset.sup_le fun x hx =>
          (mem_intervalAtoms.mp ((mem_powerset.mp h) hx)).2)
    calc
      _ = ∑ b ∈ univ.filter (· ≤ z), ∑ s ∈ (intervalAtoms a z).powerset,
           if a ⊔ s.sup id = b then (-1 : ℤ)^s.card else 0 := by
        apply sum_congr rfl
        intro b hb
        unfold crosscut
        apply sum_subset
        · intro s h
          apply mem_powerset.mpr
          intro x hx
          obtain ⟨hcov,hxb⟩ := mem_intervalAtoms.mp ((mem_powerset.mp h) hx)
          exact mem_intervalAtoms.mpr ⟨hcov,hxb.trans (mem_filter.mp hb).2⟩
        · intro s hh hn
          refine ite_eq_right fun e => hn (mem_powerset.mpr fun x hx => ?_)
          refine mem_intervalAtoms.mpr ⟨(mem_intervalAtoms.mp ((mem_powerset.mp hh) hx)).1,?_⟩
          exact e ▸ (Finset.le_sup (f := id) hx).trans le_sup_right
      _ = ∑ s ∈ (intervalAtoms a z).powerset, (-1 : ℤ)^s.card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s h
        rw [sum_eq_single (a ⊔ s.sup id)]
        · simp
        · intro b _ hb
          exact ite_eq_right (Ne.symm hb)
        · exact fun hn => False.elim (hn (mem_filter.mpr ⟨mem_univ _,hs s h⟩))
      _ = _ := by
        by_cases e : a = z
        · subst z
          have he : intervalAtoms a a = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            exact fun x hx => ((mem_intervalAtoms.mp hx).1.lt.not_ge) (mem_intervalAtoms.mp hx).2
          simp [he]
        · obtain ⟨x,hx,hxz⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne haz e)
          simpa [e] using sum_powerset_neg_one_pow_card_of_nonempty
            (show (intervalAtoms a z).Nonempty from ⟨x,mem_intervalAtoms.mpr ⟨hx,hxz⟩⟩)
  · rw [ite_eq_right (fun e => haz e.le)]
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro s _
    exact ite_eq_right fun e => haz ((le_sup_left.trans_eq e).trans (mem_filter.mp hb).2)

omit [DecidableLE L] in
theorem crosscut_zero_of_not_le {a b : L} (h : ¬ a ≤ b) :
    crosscut a b = 0 := by
  classical
  apply sum_eq_zero
  intro s _
  exact ite_eq_right fun e => h (le_sup_left.trans_eq e)

variable [OrderTop L]

theorem crosscut_eq_dual (a z : L) :
    crosscut a z = crosscut (L := Lᵒᵈ) z a := by
  classical
  let c (x y : L) : ℤ := crosscut x y
  let d (x y : L) : ℤ := crosscut (L := Lᵒᵈ) y x
  have H (x y : L) : (∑ b ∈ univ.filter (x ≤ ·), d b y) = if y = x then 1 else 0 :=
    crosscut_lower (L := Lᵒᵈ) y x
  let Z (x y : L) : ℤ := if x ≤ y then 1 else 0
  have CD (x y : L) : (∑ b, c x b * Z b y) = if x = y then 1 else 0 := by
    simpa only [Z,mul_ite,mul_one,mul_zero,←sum_filter] using crosscut_lower x y
  have DC (x y : L) : (∑ b, Z x b * d b y) = if x = y then 1 else 0 := by
    simpa only [Z,ite_mul,one_mul,zero_mul,←sum_filter,eq_comm] using H x y
  change c a z = d a z
  calc
    c a z = ∑ x, c a x * (if x = z then 1 else 0) := by simp
    _ = ∑ x, c a x * (∑ b, Z x b * d b z) := by simp only [DC]
    _ = ∑ b, (∑ x, c a x * Z x b) * d b z := by
      simp only [mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _ = d a z := by simp [CD]

theorem crosscut_upper (a z : L) :
    (∑ b ∈ univ.filter (a ≤ ·), crosscut b z) = if a = z then 1 else 0 := by
  classical
  calc
    _ = ∑ b ∈ univ.filter (a ≤ ·), crosscut (L := Lᵒᵈ) z b :=
      sum_congr rfl fun b _ => crosscut_eq_dual b z
    _ = if z = a then 1 else 0 := crosscut_lower (L := Lᵒᵈ) z a
    _ = _ := by by_cases h : a = z <;> simp [h,eq_comm]

omit [DecidableLE L] [OrderTop L] in
theorem crosscut_eq_sign_of_irredundant (a z : L)
    (h : ∀ s ⊆ intervalAtoms a z, a ⊔ s.sup id = z → s = intervalAtoms a z) :
    crosscut a z = if a ⊔ (intervalAtoms a z).sup id = z then
      (-1 : ℤ)^(intervalAtoms a z).card else 0 := by
  classical
  unfold crosscut
  apply sum_eq_single (intervalAtoms a z)
  · intro s hs hn
    exact ite_eq_right fun e => hn (h _ (mem_powerset.mp hs) e)
  · simp

/-- Uniqueness of the lower inverse of the finite zeta function. -/
theorem eq_crosscut_row_of_lower (a : L) (c : L → ℤ)
    (hc : ∀ z, (∑ b ∈ univ.filter (· ≤ z),c b) = if a = z then 1 else 0) :
    c = crosscut a := by
  classical
  funext z
  let Z (x y : L) : ℤ := if x ≤ y then 1 else 0
  have H (z : L) : (∑ b,c b * Z b z) = if a = z then 1 else 0 := by
    simpa only [Z,mul_ite,mul_one,mul_zero,←sum_filter] using hc z
  have G (x z : L) : (∑ b,Z x b * crosscut b z) = if x = z then 1 else 0 := by
    simpa only [Z,ite_mul,one_mul,zero_mul,←sum_filter] using crosscut_upper x z
  calc
    c z = ∑ x, c x * (if x = z then 1 else 0) := by simp
    _ = ∑ x, c x * (∑ b, Z x b * crosscut b z) := by simp only [G]
    _ = ∑ b, (∑ x, c x * Z x b) * crosscut b z := by
      simp only [mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _ = crosscut a z := by simp [H]


theorem crosscut_upper_interval_transport {K : Type*} [Fintype K] [DecidableEq K]
    [Lattice K] [OrderBot K] [DecidableLE K] (a b : L) (hab : a ≤ b)
    (e : {x : L // a ≤ x} ≃o K) :
    crosscut a b = crosscut (e ⟨a,le_rfl⟩) (e ⟨b,hab⟩) := by
  classical
  let c (x : L) : ℤ := if h : a ≤ x then crosscut (e ⟨a,le_rfl⟩) (e ⟨x,h⟩) else 0
  have H := eq_crosscut_row_of_lower a c (by
    intro z
    by_cases hz : a ≤ z
    · let v : K := e ⟨z,hz⟩
      calc
        _ = ∑ x ∈ (univ.filter (· ≤ z)).filter (a ≤ ·), c x := by
          rw [Finset.sum_filter (p := (a ≤ ·))]
          apply sum_congr rfl
          intro x _
          by_cases h : a ≤ x <;> simp [h,c]
        _ = ∑ y ∈ univ.filter (· ≤ v), crosscut (e ⟨a,le_rfl⟩) y := by
          refine (Finset.sum_bij (fun y _ => (e.symm y).val) ?_ ?_ ?_ ?_).symm
          · intro y hy
            have hy' : e.symm y ≤ (⟨z,hz⟩ : {x : L // a ≤ x}) := by
              simpa [v] using e.symm.monotone ((mem_filter.mp hy).2)
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy'⟩,(e.symm y).2⟩
          · intro y _ y' _ h
            exact e.symm.injective (Subtype.ext h)
          · intro x hx
            have hax := (mem_filter.mp hx).2
            exact ⟨e ⟨x,hax⟩,mem_filter.mpr ⟨mem_univ _,
              e.monotone (show (⟨x,hax⟩ : {x : L // a ≤ x}) ≤ ⟨z,hz⟩
                from (mem_filter.mp (mem_filter.mp hx).1).2)⟩,by simp⟩
          · intro y _
            simp only [c,dite_eq_left (e.symm y).2,e.apply_symm_apply]
        _ = _ := by
          rw [crosscut_lower]
          have he : e ⟨a,le_rfl⟩=v ↔ a=z := by
            exact e.injective.eq_iff.trans Subtype.ext_iff
          exact if_congr he rfl rfl
    · rw [ite_eq_right (fun h => hz h.le)]
      apply sum_eq_zero
      intro x hx
      exact dite_eq_right (fun h => hz (h.trans (mem_filter.mp hx).2)))
  have hb := congrFun H b
  simpa only [c,dite_eq_left hab] using hb.symm

#print axioms crosscut_lower
#print axioms crosscut_upper
end KiwiLean.Speyer.Structure.Cells
