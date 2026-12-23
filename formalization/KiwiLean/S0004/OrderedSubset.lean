import KiwiLean.S0004.Projection
import Mathlib.Data.Finset.Sort

/-! Choose the ordered coarse knot sequence explicitly for any finite subset.
No choice of an increasing parametrization, or proof that it exists, is left to
the caller of the projection theorem. -/
namespace KiwiLean.S0004
open Set
variable {m : ℕ}

/-- Index the sampled endpoints and selected interior positions in order,
continuing monotonically beyond the right endpoint for the chain API. -/
noncomputable def selectedIndex (s : Finset (Fin m)) : ℕ → ℕ
  | 0 => 0
  | r+1 => if h : r<s.card then (s.orderEmbOfFin rfl ⟨r,h⟩).val+1 else m+1+(r-s.card)

lemma selectedIndex_strictMono (s : Finset (Fin m)) : StrictMono (selectedIndex s) := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r with
  | zero => simp only [selectedIndex]; split <;> omega
  | succ r =>
    by_cases h : r<s.card
    · by_cases h' : r+1<s.card
      · have ho := (s.orderEmbOfFin rfl).strictMono (show (⟨r,h⟩ : Fin s.card) < ⟨r+1,h'⟩ by exact Nat.lt_succ_self _)
        change ((s.orderEmbOfFin rfl) ⟨r,h⟩).val < ((s.orderEmbOfFin rfl) ⟨r+1,h'⟩).val at ho
        simpa only [selectedIndex,dite_eq_left h,dite_eq_left h',Nat.add_lt_add_iff_right] using ho
      · simp only [selectedIndex,dite_eq_left h,dite_eq_right h']
        have ht := (s.orderEmbOfFin rfl ⟨r,h⟩).isLt
        omega
    · have h' : ¬r+1<s.card := by omega
      simp only [selectedIndex,dite_eq_right h,dite_eq_right h']; omega

@[simp] lemma selectedIndex_last (s : Finset (Fin m)) : selectedIndex s (s.card+1)=m+1 := by
  simp [selectedIndex]

@[simp] lemma selectedIndex_interior (s : Finset (Fin m)) (i : Fin s.card) :
    selectedIndex s (i.val+1) = (s.orderEmbOfFin rfl i).val+1 := by
  simp [selectedIndex,i.isLt]

/-- Actual sorted restricted chain. As a `Set` of height coordinates it can be
measured directly, even for the empty selection and collapsed ceilings. -/
noncomputable def selectedChain (x : ℕ → ℝ) (U : Fin m → ℝ) (s : Finset (Fin m)) : Set (Fin s.card → ℝ) :=
  PolygonalPoly (x ∘ selectedIndex s) (fun i => U (s.orderEmbOfFin rfl i))

/-- All input data are common endpoint knots, the full ceiling, and the subset.
Both inclusions of the *actual* coordinate projection now follow with no lifting
or coarse-parametrization assumptions. -/
theorem selectedChain_eq_image (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hU : ConcaveChain x U) (s : Finset (Fin m)) :
    (fun y : Fin m → ℝ => fun i : Fin s.card => y (s.orderEmbOfFin rfl i)) '' PolygonalPoly x U =
      selectedChain x U s := by
  apply polygonalPoly_project x (x ∘ selectedIndex s) hx (hx.comp (selectedIndex_strictMono s))
    (s.orderEmbOfFin rfl) rfl _ _ U hU₀ hU
  · simp
  · intro j; simp

#print axioms selectedChain_eq_image
end KiwiLean.S0004
