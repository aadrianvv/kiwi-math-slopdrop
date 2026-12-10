module
public import Mathlib.Basic.Real.Basic
public import KiwiLean.Wave14_4Order
import Mathlib.Tactic.Linarith

/-! Strict sign relations for the finite Λ certificates. No uniform-position
assumption is required for brackets absent from the proof. -/
@[expose] public section
namespace KiwiLean.Wave14_4

def Rel (b : Bool) (x y : ℝ) : Prop := if b then 0 < x*y else x*y < 0

theorem rel_symm {b : Bool} {x y : ℝ} (h : Rel b x y) : Rel b y x := by
  simpa only [Rel, mul_comm y x] using h

theorem rel_chain {a b : Bool} {x y z : ℝ} (h : Rel a x y) (g : Rel b y z) :
    Rel (a == b) x z := by
  cases a <;> cases b <;>
    simp [Rel, mul_pos_iff, mul_neg_iff] at * <;>
    grind

theorem rel_cases {x y : ℝ} (hx : Rel true x x) (hy : Rel true y y) :
    Rel true x y ∨ Rel false x y := by
  simp only [Rel, ite_true, Bool.false_eq_true, ite_false, mul_pos_iff, mul_neg_iff] at *
  grind

def orderedBracket (B : List ℤ → ℝ) (xs : List ℤ) : ℝ :=
  if sortPositive xs then B (canonLabels xs) else -B (canonLabels xs)

def ThreeTerm (d : ℕ) (B : List ℤ → ℝ) : Prop :=
  ∀ I : List ℤ, I.length = d → ∀ a b c e : ℤ, (I++[a,b,c,e]).Nodup →
    orderedBracket B (I++[a,b])*orderedBracket B (I++[c,e]) -
    orderedBracket B (I++[a,c])*orderedBracket B (I++[b,e]) +
    orderedBracket B (I++[a,e])*orderedBracket B (I++[b,c]) = 0

def FacetSides (B : List ℤ → ℝ) (facets : List (List ℤ)) (vertices : List ℤ) : Prop :=
  ∀ f ∈ facets, ∀ v ∈ vertices, v ∉ f → ∀ w ∈ vertices, w ∉ f →
    0 < orderedBracket B (f++[v]) * orderedBracket B (f++[w])

theorem rel_facet {B : List ℤ → ℝ} {facets : List (List ℤ)} {vertices : List ℤ}
    (h : FacetSides B facets vertices) (f : List ℤ) (v w : ℤ)
    (hf : f ∈ facets) (hv : v ∈ vertices ∧ v ∉ f) (hw : w ∈ vertices ∧ w ∉ f) :
    Rel (sortPositive (f++[v]) == sortPositive (f++[w]))
      (B (canonLabels (f++[v]))) (B (canonLabels (f++[w]))) := by
  have hi := h f hf v hv.1 hv.2 w hw.1 hw.2
  cases a : sortPositive (f++[v]) <;> cases b : sortPositive (f++[w]) <;>
    simpa [orderedBracket,Rel,a,b] using hi

theorem checked_facet {B : List ℤ → ℝ} {facets : List (List ℤ)} {vertices : List ℤ}
    (h : FacetSides B facets vertices) (f : List ℤ) (v w : ℤ)
    (hf : f ∈ facets) (hv : v ∈ vertices ∧ v ∉ f) (hw : w ∈ vertices ∧ w ∉ f)
    {b : Bool} {i j : List ℤ} (norm : (sortPositive (f++[v]) == sortPositive (f++[w])) = b ∧
      canonLabels (f++[v]) = i ∧ canonLabels (f++[w]) = j) : Rel b (B i) (B j) := by
  obtain ⟨rfl,rfl,rfl⟩ := norm
  exact rel_facet h f v w hf hv hw

end KiwiLean.Wave14_4
