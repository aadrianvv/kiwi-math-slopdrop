module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotSets

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped Classical
variable {E : Type*} {m n : ℕ}

noncomputable def jointChart (e : E) (a : Fin m → E) (b : Fin n → E) : Fin (m+n+1) → E :=
  Fin.cases e (Sum.elim a b ∘ finSumFinEquiv.symm)

theorem jointChart_at (e : E) (a : Fin m → E) (b : Fin n → E) :
    jointChart e a b 0=e := rfl

theorem jointChart_off (e : E) (a : Fin m → E) (b : Fin n → E) :
    jointChart e a b ∘ (0 : Fin (m+n+1)).succAbove = Sum.elim a b ∘ finSumFinEquiv.symm := by
  funext i
  simp [jointChart]

theorem jointChart_left (e : E) (a : Fin m → E) (b : Fin n → E) :
    jointChart e a b ∘ pivotIndexLeft 0 0 = Fin.cases e a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [jointChart_at]
  · have H := pivotIndexLeft_off (n:=n) (0 : Fin (m+1)) 0 j
    rw [Fin.succAbove_zero] at H
    change jointChart e a b (pivotIndexLeft 0 0 j.succ) = _
    rw [H]
    simp [jointChart]

theorem jointChart_right (e : E) (a : Fin m → E) (b : Fin n → E) :
    jointChart e a b ∘ pivotIndexRight 0 0 = Fin.cases e b := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [jointChart_at]
  · have H := pivotIndexRight_off (m:=m) (0 : Fin (n+1)) 0 j
    rw [Fin.succAbove_zero] at H
    change jointChart e a b (pivotIndexRight 0 0 j.succ) = _
    rw [H]
    simp [jointChart]

theorem chart_range_cases {k : ℕ} (e : E) (a : Fin k → E) :
    range (Fin.cases e a) = insert e (range a) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.cases ?_ (fun t => ?_) j
    · exact mem_insert e _
    · exact mem_insert_of_mem _ (mem_range_self t)
  · intro H
    rcases mem_insert_iff.mp H with rfl | ⟨j,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,rfl⟩

theorem joint_off_range (a : Fin m → E) (b : Fin n → E) :
    range (Sum.elim a b ∘ finSumFinEquiv.symm) = range a ∪ range b := by
  rw [range_comp,finSumFinEquiv.symm.surjective.range_eq,image_univ]
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    cases j with
    | inl t => exact Or.inl (mem_range_self t)
    | inr t => exact Or.inr (mem_range_self t)
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Sum.inl j,rfl⟩
    · exact ⟨Sum.inr j,rfl⟩

theorem jointChart_inj (e : E) (a : Fin m → E) (b : Fin n → E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hd : Disjoint (range a) (range b))
    (hea : e ∉ range a) (heb : e ∉ range b) : Function.Injective (jointChart e a b) := by
  have H : Function.Injective (Sum.elim a b) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (ha h)
    · exact False.elim (disjoint_left.mp hd (mem_range_self i) ⟨j,h.symm⟩)
    · exact False.elim (disjoint_left.mp hd (mem_range_self j) ⟨i,h⟩)
    · exact congrArg Sum.inr (hb h)
  let c := Sum.elim a b ∘ finSumFinEquiv.symm
  have hc : Function.Injective c := H.comp finSumFinEquiv.symm.injective
  have hec : e ∉ range c := by rw [show range c=range a ∪ range b from joint_off_range a b]; exact not_or.mpr ⟨hea,heb⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
    exact False.elim (hec ⟨j,h.symm⟩)
  · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · exact False.elim (hec ⟨i,h⟩)
    · exact congrArg Fin.succ (hc h)

#print axioms jointChart_inj
end KiwiLean.Speyer.Structure
