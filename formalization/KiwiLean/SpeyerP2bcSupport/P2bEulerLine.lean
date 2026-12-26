module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

noncomputable def indicator {α : Type*} (S : Set α) (x : α) : ℚ := if x ∈ S then 1 else 0

inductive OpenLinePiece
  | empty
  | point (a : ℝ)
  | interval (a b : ℝ) (hab : a<b)

def OpenLinePiece.carrier : OpenLinePiece → Set ℝ
  | .empty => ∅
  | .point a => {a}
  | .interval a b _ => Ioo a b

def OpenLinePiece.euler : OpenLinePiece → ℚ
  | .empty => 0
  | .point _ => 1
  | .interval _ _ _ => -1

def OpenLinePiece.leftCarrier : OpenLinePiece → Set ℝ
  | .empty => ∅
  | .point _ => ∅
  | .interval a b _ => Ioc a b

noncomputable def OpenLinePiece.endpoints : OpenLinePiece → Finset ℝ
  | .empty => ∅
  | .point a => {a}
  | .interval a b _ => {a,b}

theorem OpenLinePiece.left_subtract (P : OpenLinePiece) (x : ℝ) :
    indicator P.carrier x-indicator P.leftCarrier x =
      match P with
      | .empty => 0
      | .point a => indicator {a} x
      | .interval _ b _ => -indicator {b} x := by
  cases P with
  | empty => simp [carrier,leftCarrier,indicator]
  | point a => simp [carrier,leftCarrier,indicator]
  | interval a b hab =>
    by_cases h : x=b
    · subst x; simp [carrier,leftCarrier,indicator,hab]
    · have E : x∈Ioo a b ↔ x∈Ioc a b := by
        exact ⟨fun hx=>⟨hx.1,hx.2.le⟩,fun hx=>⟨hx.1,lt_of_le_of_ne hx.2 h⟩⟩
      simp only [carrier,leftCarrier,indicator,E,mem_singleton_iff,ite_eq_right h,neg_zero]
      split <;> simp_all

theorem OpenLinePiece.left_carrier_from_below (P : OpenLinePiece) (x y : ℝ) (hy : y<x)
    (h : ∀ a ∈ P.endpoints, a<x → a<y) :
    y∈P.carrier ↔ x∈P.leftCarrier := by
  cases P with
  | empty => simp [carrier,leftCarrier]
  | point a =>
    simp only [carrier,leftCarrier,mem_singleton_iff,mem_empty_iff_false,iff_false]
    rintro rfl
    exact (lt_irrefl _) (h y (by simp [endpoints]) hy)
  | interval a b hab =>
    simp only [carrier,leftCarrier,mem_Ioo,mem_Ioc]
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₁.trans hy,le_of_not_gt ?_⟩
      intro hx
      exact (not_lt_of_ge h₂.le) (h b (by simp [endpoints]) hx)
    · rintro ⟨h₁,h₂⟩
      exact ⟨h a (by simp [endpoints]) h₁,hy.trans_le h₂⟩

theorem OpenLinePiece.sum_left_subtract (P : OpenLinePiece) (S : Finset ℝ)
    (h : P.endpoints ⊆ S) :
    ∑ x ∈ S, (indicator P.carrier x-indicator P.leftCarrier x) = P.euler := by
  simp only [left_subtract]
  have H (a : ℝ) (ha : a∈S) : ∑ x ∈ S, indicator ({a}:Set ℝ) x = 1 := by
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [indicator]
    · intro x _ hx; simp [indicator,hx]
  cases P with
  | empty => simp [euler]
  | point a =>
    exact H a (h (by simp [endpoints]))
  | interval a b hab =>
    change (∑ x ∈ S, -indicator {b} x) = -1
    rw [Finset.sum_neg_distrib,H b (h (by simp [endpoints]))]

theorem open_line_euler_relation {I : Type*} [Fintype I] (P : I→OpenLinePiece) (c : I→ℚ)
    (H : ∀ t, ∑ i,c i*indicator (P i).carrier t = 0) :
    ∑ i,c i*(P i).euler=0 := by
  let S : Finset ℝ := Finset.univ.biUnion (fun i => (P i).endpoints)
  have incl (i : I) : (P i).endpoints ⊆ S := fun y hy =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩
  have K (x : ℝ) : ∑ i,c i*indicator (P i).leftCarrier x = 0 := by
    let B := S.filter (fun a=>a<x)
    have chooseY : ∃ y<x, ∀ a∈B, a<y := by
      by_cases hB : B.Nonempty
      · let b := B.max' hB
        have hbx : b<x := (Finset.mem_filter.mp (B.max'_mem hB)).2
        refine ⟨(b+x)/2,by linarith,?_⟩
        intro a ha
        have al := B.le_max' a ha
        linarith
      · refine ⟨x-1,by linarith,?_⟩
        intro a ha; exact (hB ⟨a,ha⟩).elim
    obtain ⟨y,hy,hsmall⟩ := chooseY
    have J (i : I) : indicator (P i).leftCarrier x = indicator (P i).carrier y := by
      simp only [indicator,(OpenLinePiece.left_carrier_from_below (P i) x y hy
        (fun a ha hx=>hsmall a (Finset.mem_filter.mpr ⟨incl i ha,hx⟩))).symm]
    simp only [J,H]
  calc
    _ = ∑ i, ∑ x ∈ S, c i*(indicator (P i).carrier x-indicator (P i).leftCarrier x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, (P i).sum_left_subtract S (incl i)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro x _
      simp only [mul_sub,Finset.sum_sub_distrib,H,K,sub_self]

#print axioms open_line_euler_relation
end KiwiLean.Speyer.Structure.Cells
