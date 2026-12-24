import KiwiLean.S0004.MinkowskiChains
import Mathlib.Tactic.Positivity

/-! Instantiate the obstacle lemma on actual sorted abscissae, including the
left and right zero boundary heights. -/
namespace KiwiLean.S0004

open scoped BigOperators Pointwise
open Set

variable {m : ℕ}

/-- The left and right interpolation weights at interior position i+1. -/
noncomputable def leftWeight (x : ℕ → ℝ) (i : Fin m) : ℝ :=
  (x (i.val+2)-x (i.val+1))/(x (i.val+2)-x i.val)
noncomputable def rightWeight (x : ℕ → ℝ) (i : Fin m) : ℝ :=
  (x (i.val+1)-x i.val)/(x (i.val+2)-x i.val)

/-- The actual matrix of the neighboring interior heights in the manuscript. -/
noncomputable def chainMatrix (x : ℕ → ℝ) (i j : Fin m) : ℝ :=
  (if j.val + 1 = i.val then leftWeight x i else 0) +
  (if i.val + 1 = j.val then rightWeight x i else 0)

lemma chainMatrix_nonneg {x : ℕ → ℝ} (hx : StrictMono x) :
    ∀ i j : Fin m, 0 ≤ chainMatrix x i j := by
  intro i j
  have h₁ : 0 < x (i.val+2)-x (i.val+1) := sub_pos.mpr (hx (by omega))
  have h₂ : 0 < x (i.val+1)-x i.val := sub_pos.mpr (hx (by omega))
  have h₃ : 0 < x (i.val+2)-x i.val := sub_pos.mpr (hx (by omega))
  unfold chainMatrix leftWeight rightWeight
  split <;> split <;> positivity

/-- Height at the neighboring left interior position, or zero at the endpoint. -/
def prevHeight (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : 0 < i.val then y ⟨i.val-1, by omega⟩ else 0

/-- Height at the neighboring right interior position, or zero at the endpoint. -/
def nextHeight (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.val+1 < m then y ⟨i.val+1,h⟩ else 0

lemma sum_left_neighbor (x : ℕ → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin m, (if j.val+1 = i.val then leftWeight x i else 0)*y j) =
      leftWeight x i * prevHeight y i := by
  classical
  by_cases hi : 0 < i.val
  · let k : Fin m := ⟨i.val-1,by omega⟩
    have hk : k.val+1 = i.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp [hk,prevHeight,hi,k]
    · intro j hj hne
      have he : ¬ j.val+1 = i.val := by
        intro h
        apply hne
        apply Fin.ext
        dsimp [k]
        omega
      simp [he]
    · simp
  · have hzero : i.val = 0 := by omega
    simp [hzero,prevHeight]

lemma sum_right_neighbor (x : ℕ → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin m, (if i.val+1 = j.val then rightWeight x i else 0)*y j) =
      rightWeight x i * nextHeight y i := by
  classical
  by_cases hi : i.val+1 < m
  · let k : Fin m := ⟨i.val+1,hi⟩
    rw [Finset.sum_eq_single k]
    · change (if i.val+1 = i.val+1 then rightWeight x i else 0)*y k = _
      rw [ite_eq_left rfl,nextHeight,dite_eq_left hi]
    · intro j hj hne
      have he : ¬ i.val+1 = j.val := by
        intro h
        apply hne
        apply Fin.ext
        exact h.symm
      simp [he]
    · simp
  · rw [nextHeight,dite_eq_right hi,mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have he : ¬ i.val+1 = j.val := by omega
    simp [he]

lemma chain_neighbor_formula (x : ℕ → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    neighbor (chainMatrix x) y i =
      leftWeight x i * prevHeight y i + rightWeight x i * nextHeight y i := by
  simp only [neighbor,chainMatrix,add_mul,Finset.sum_add_distrib,
    sum_left_neighbor,sum_right_neighbor]

/-- Concavity of polygonal interpolation at each triple of consecutive
abscissae, expressed by the local chord interpolation inequality. -/
def ConcaveChain (x : ℕ → ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ i, (x (i.val+2)-x (i.val+1))*prevHeight y i +
       (x (i.val+1)-x i.val)*nextHeight y i ≤ (x (i.val+2)-x i.val)*y i

lemma chain_concave_iff_neighbor {x : ℕ → ℝ} (hx : StrictMono x) (y : Fin m → ℝ) :
    ConcaveChain x y ↔ ∀ i, neighbor (chainMatrix x) y i ≤ y i := by
  unfold ConcaveChain
  apply forall_congr'
  intro i
  rw [chain_neighbor_formula,leftWeight,rightWeight]
  have hp : 0 < x (i.val+2)-x i.val := sub_pos.mpr (hx (by omega))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hp,mul_comm (y i)]

/-- The manuscript's full polytope L(U), with fixed zero boundary heights and
all interior heights nonnegative. It is the same set as the matrix polytope. -/
def PolygonalPoly (x : ℕ → ℝ) (U : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ U i) ∧ ConcaveChain x y}

lemma polygonalPoly_eq {x : ℕ → ℝ} (hx : StrictMono x) (U : Fin m → ℝ) :
    PolygonalPoly x U = ChainPoly (chainMatrix x) U := by
  ext y
  change ((∀ i,0 ≤ y i ∧ y i ≤ U i) ∧ ConcaveChain x y) ↔ _
  rw [chain_concave_iff_neighbor hx]
  constructor
  · intro h i
    exact ⟨(h.1 i).1,(h.1 i).2,h.2 i⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1,(h i).2.1⟩,fun i => (h i).2.2⟩

/-- Minkowski additivity (2) with actual abscissae and weak concave ceilings. -/
theorem polygonalPoly_add {x : ℕ → ℝ} (hx : StrictMono x) {U V : Fin m → ℝ}
    (hU₀ : ∀ i, 0 ≤ U i) (hV₀ : ∀ i, 0 ≤ V i)
    (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    PolygonalPoly x (U+V) = PolygonalPoly x U + PolygonalPoly x V := by
  simp only [polygonalPoly_eq hx]
  exact chainPoly_add (chainMatrix_nonneg hx)
    (fun i => ⟨hU₀ i,(chain_concave_iff_neighbor hx U).mp hU i⟩)
    (fun i => ⟨hV₀ i,(chain_concave_iff_neighbor hx V).mp hV i⟩)

end KiwiLean.S0004
