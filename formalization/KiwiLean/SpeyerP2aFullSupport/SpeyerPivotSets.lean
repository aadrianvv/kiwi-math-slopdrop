module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotIndicators
public import KiwiLean.SpeyerP2aFullSupport.SpeyerParallelBases

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped Classical
variable {m n : ℕ}

def pivotIndexLeft (p : Fin (m+1)) (r : Fin (m+n+1)) : Fin (m+1) → Fin (m+n+1) :=
  @Fin.insertNth m (fun _ => Fin (m+n+1)) p r (fun i => r.succAbove (finSumFinEquiv (.inl i)))

def pivotIndexRight (q : Fin (n+1)) (r : Fin (m+n+1)) : Fin (n+1) → Fin (m+n+1) :=
  @Fin.insertNth n (fun _ => Fin (m+n+1)) q r (fun j => r.succAbove (finSumFinEquiv (.inr j)))

@[simp] theorem pivotIndexLeft_at (p : Fin (m+1)) (r : Fin (m+n+1)) :
    pivotIndexLeft p r p = r := Fin.insertNth_apply_same _ _ _

@[simp] theorem pivotIndexRight_at (q : Fin (n+1)) (r : Fin (m+n+1)) :
    pivotIndexRight q r q = r := Fin.insertNth_apply_same _ _ _

@[simp] theorem pivotIndexLeft_off (p : Fin (m+1)) (r : Fin (m+n+1)) (i : Fin m) :
    pivotIndexLeft p r (p.succAbove i) = r.succAbove (finSumFinEquiv (.inl i)) :=
  Fin.insertNth_apply_succAbove _ _ _ _

@[simp] theorem pivotIndexRight_off (q : Fin (n+1)) (r : Fin (m+n+1)) (i : Fin n) :
    pivotIndexRight q r (q.succAbove i) = r.succAbove (finSumFinEquiv (.inr i)) :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem pivot_index_range_inter (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    Set.range (pivotIndexLeft p r) ∩ Set.range (pivotIndexRight q r) = {r} := by
  ext x
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    by_cases H : x=r
    · exact H
    · have hA : a≠p := fun h => H (by simpa [h] using ha.symm)
      have hB : b≠q := fun h => H (by simpa [h] using hb.symm)
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hA
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hB
      simp only [pivotIndexLeft_off,pivotIndexRight_off] at ha hb
      have K := finSumFinEquiv.injective (Fin.succAbove_right_injective (ha.trans hb.symm))
      cases K
  · intro H
    have H' : x=r := H
    subst x
    exact ⟨⟨p,pivotIndexLeft_at p r⟩,⟨q,pivotIndexRight_at q r⟩⟩

theorem pivot_index_range_union (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) :
    Set.range (pivotIndexLeft p r) ∪ Set.range (pivotIndexRight q r) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases eq_or_ne x r with rfl | hx
  · exact Or.inl ⟨p,pivotIndexLeft_at p _⟩
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective i
    cases j with
    | inl a => exact Or.inl ⟨p.succAbove a,pivotIndexLeft_off _ _ _⟩
    | inr b => exact Or.inr ⟨q.succAbove b,pivotIndexRight_off _ _ _⟩

theorem pivot_bit_at_low (u v : ℤ) (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) (h : u+v≤1) :
    u+v = if u=1 ∨ v=1 then 1 else 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num at *

theorem pivot_bit_at_high (u v : ℤ) (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) (h : 1≤u+v) :
    u+v-1 = if u=1 ∧ v=1 then 1 else 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num at *

#print axioms pivot_index_range_inter
end KiwiLean.Speyer.Structure
