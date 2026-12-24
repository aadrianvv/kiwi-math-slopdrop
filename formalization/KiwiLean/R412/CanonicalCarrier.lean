import KiwiLean.R412.CarrierChain

/-!
# R412: partitions represented by their own members

Relabel each color class by its first member in the supplied vertex
list. This is a linear search using only decidable color equality. The
partition, its padding witnesses and its local multiplicity bounds are
unchanged. A representative then takes just one color evaluation even
on empty cells: the label itself is used precisely when it belongs.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Tower
open Shifts

variable {X : Type*} [DecidableEq X] {M : ℕ} {vertices : List X}

/-- First vertex with the indicated color, or the color itself on a miss. -/
def first (c : X → X) (y : X) : List X → X
  | [] => y
  | x :: l => if c x = y then x else first c y l

def label (c : X → X) (vertices : List X) (x : X) : X :=
  first c (c x) vertices

lemma first_color (c : X → X) {x : X} (hx : x ∈ vertices) :
    c (first c (c x) vertices) = c x := by
  induction vertices with
  | nil => simp at hx
  | cons y l ih =>
    rw [first]
    split
    · assumption
    · next hn =>
      apply ih
      exact (List.mem_cons.mp hx).resolve_left (fun h => hn (congrArg c h.symm))

lemma label_eq (hv : ∀ x, x ∈ vertices) (c : X → X) (x y : X) :
    label c vertices x = label c vertices y ↔ c x = c y := by
  refine ⟨fun h => ?_,fun h => by rw [label,label,h]⟩
  exact (first_color c (hv x)).symm.trans ((congrArg c h).trans (first_color c (hv y)))

def SelfNamed (T : Tower X M) : Prop :=
  ∀ h i x, T.color h i (T.color h i x) = T.color h i x

def code (vertices : List X) (q : Fin M → X → X) (i : Fin M) :=
  label (q i) vertices

lemma code_idem (hv : ∀ x, x ∈ vertices) (q : Fin M → X → X) (i : Fin M) (x : X) :
    code vertices q i (code vertices q i x) = code vertices q i x :=
  (label_eq hv _ _ _).mpr (first_color _ (hv x))

def fastSeed (T : Tower X M) (h : ℕ) (t : Cell X M) :=
  if T.color h t.1 t.2 = t.2 then t.2 else T.fallback

variable [Fintype X]

omit [DecidableEq X] in
lemma cells_iff {T : Tower X M} {h : ℕ} {t : Cell X M} {x : X} :
    x ∈ T.cells h t ↔ T.color h t.1 x = t.2 := by
  classical
  simp [cells]

theorem fastSeed_eq {T : Tower X M} (H : T.SelfNamed) (h : ℕ) (t : Cell X M) :
    T.fastSeed h t = T.seed h t := by
  rw [fastSeed,seed,representative]
  by_cases ht : T.color h t.1 t.2 = t.2
  · rw [ite_eq_left ht,ite_eq_left (show t.2 ∈ T.cells h t from cells_iff.mpr ht)]
  have he : ¬(T.cells h t).Nonempty := by
    rintro ⟨x,hx⟩
    have hc : T.color h t.1 x = t.2 := cells_iff.mp hx
    exact ht (by rw [← hc,H h t.1 x])
  rw [ite_eq_right ht,ite_eq_right (fun ha => he ⟨_,ha⟩),dite_eq_right he]

omit [DecidableEq X] in
lemma reimage {q : Fin M → X → X} {D : PseudoMetricSpace X} {U : ℝ} (H : Partitions D U M q)
    (i : Fin M) (x : X) (f : X → X) :
    letI := Classical.typeDecidableEq X
    ((univ.filter fun y => pdist D x y ≤ U/(8*M)).image (f ∘ q i)).card ≤ M := by
  classical
  rw [← image_image]
  exact card_image_le.trans (H.2.2 i x)

theorem code_partitions (hv : ∀ x, x ∈ vertices) {q : Fin M → X → X}
    {D : PseudoMetricSpace X} {U : ℝ} (H : Partitions D U M q) :
    Partitions D U M (code vertices q) := by
  refine ⟨fun i x y h => H.1 i x y ((label_eq hv (q i) x y).mp h),?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := H.2.1 x
    exact ⟨i,fun y h => (label_eq hv _ _ _).mpr (hi y h)⟩
  intro i x
  exact reimage H i x (fun y => first (q i) y vertices)

#print axioms fastSeed_eq
#print axioms code_partitions
end KiwiLean.R412.Bump.Tower
