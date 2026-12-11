module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrientations
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K]

def orderOrientation (s : FinOrder (n+1)) : Finset (EdgeIndex n) :=
  Finset.univ.filter (fun a => atPos s a.val.1 < atPos s a.val.2)

theorem orientation_forward_iff (B : Finset (EdgeIndex n)) {i j : Fin (n+1)} (h : i < j) :
    orientation B i j ↔ (⟨(i,j),h⟩ : EdgeIndex n) ∈ B := by
  constructor
  · rintro (⟨_,hB⟩ | ⟨h',_⟩)
    · exact hB
    · exact False.elim (h.asymm h')
  · intro hm
    exact Or.inl ⟨h,hm⟩

theorem orderOrientation_spec (s : FinOrder (n+1)) (i j : Fin (n+1)) :
    orientation (orderOrientation s) i j ↔ atPos s i < atPos s j := by
  by_cases he : i=j
  · subst j
    simp [orientation_irrefl]
  rcases lt_or_gt_of_ne he with h | h
  · rw [orientation_forward_iff _ h]
    simp [orderOrientation]
  · have H := orientation_forward_iff (orderOrientation s) h
    have H' : orientation (orderOrientation s) j i ↔ atPos s j < atPos s i := by
      simpa [orderOrientation] using H
    constructor
    · intro ho
      have hh : ¬atPos s j < atPos s i := fun h => orientation_asymm _ ho (H'.mpr h)
      have hn : atPos s j ≠ atPos s i := fun H => he (s.symm.injective (Fin.ext H.symm))
      omega
    · intro ht
      exact (orientation_total _ he).resolve_right (fun hs => ht.asymm (H'.mp hs))

theorem orientation_eq_orderOrientation (B : Finset (EdgeIndex n)) (s : FinOrder (n+1))
    (h : ∀ i j, orientation B i j ↔ atPos s i < atPos s j) : B = orderOrientation s := by
  ext a
  obtain ⟨⟨i,j⟩,hij⟩ := a
  rw [← orientation_forward_iff _ hij,← orientation_forward_iff _ hij,h,orderOrientation_spec]

theorem orderOrientation_injective : Function.Injective (orderOrientation (n:=n)) := by
  intro s t h
  have H (i j) : atPos s i < atPos s j ↔ atPos t i < atPos t j := by
    rw [← orderOrientation_spec, h,orderOrientation_spec]
  let e : Equiv.Perm (Fin (n+1)) := t.symm * s
  have hmono : Monotone e := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · have h' : atPos s (s i) < atPos s (s j) := by simpa [atPos] using hij
      exact ((H _ _).mp h').le
  have he := (Equiv.Perm.monotone_iff _).mp hmono
  apply Equiv.ext
  intro i
  have he' : t.symm (s i) = i := congrFun (congrArg Equiv.toFun he) i
  simpa only [Equiv.apply_symm_apply] using congrArg t he'

noncomputable def orientationValue (F : FinOrder (n+1) → K) (O : Finset (EdgeIndex n)) : K :=
  if h : ∃ s, O = orderOrientation s then F (Classical.choose h) else 0

theorem orientationValue_order (F : FinOrder (n+1) → K) (s : FinOrder (n+1)) :
    orientationValue F (orderOrientation s) = F s := by
  unfold orientationValue
  let h : ∃ t, orderOrientation s = orderOrientation t := ⟨s,rfl⟩
  rw [dite_eq_left h]
  rw [← orderOrientation_injective (Classical.choose_spec h)]

theorem orientationValue_sum (F : FinOrder (n+1) → K) :
    (∑ O ∈ (Finset.univ : Finset (EdgeIndex n)).powerset, orientationValue F O) =
      ∑ s, F s := by
  classical
  let S : Finset (Finset (EdgeIndex n)) := Finset.univ.image orderOrientation
  have hS : S ⊆ (Finset.univ : Finset (EdgeIndex n)).powerset :=
    fun a _ => Finset.mem_powerset.mpr (Finset.subset_univ a)
  rw [← Finset.sum_subset hS (fun O _ hO => ?_)]
  · unfold S
    rw [Finset.sum_image (fun _ _ _ _ h => orderOrientation_injective h)]
    simp only [orientationValue_order]
  · unfold orientationValue
    have hn : ¬ ∃ s, O = orderOrientation s := by
      rintro ⟨s,rfl⟩
      exact hO (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)
    rw [dite_eq_right hn]

theorem cycle_not_orderOrientation {O : Finset (EdgeIndex n)} {i j k : Fin (n+1)}
    (hi : orientation O i j) (hj : orientation O j k) (hk : orientation O k i) :
    ¬∃ s, O = orderOrientation s := by
  rintro ⟨s,rfl⟩
  exact lt_irrefl _ (((orderOrientation_spec s _ _).mp hi).trans
    (((orderOrientation_spec s _ _).mp hj).trans ((orderOrientation_spec s _ _).mp hk)))

#print axioms orientationValue_sum
end KiwiLean.Speyer.Structure
