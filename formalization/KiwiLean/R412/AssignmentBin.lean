import KiwiLean.R412.StarTuples
import Mathlib.Algebra.Order.Floor.Ring

/-!
# R412: the bins of a fixed assignment

Take *every* occurrence of a maximizing pair and a chosen edge,
not merely a deterministic tie breaking. The actual position of
this assignment is its affine prediction, so half-open bins give
a clustered relation even at multiway ties.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree
open Tuples

def cell (r t : ℝ) : ℤ := ⌊t/r⌋

def slot (r t : ℝ) := {u | cell r u = cell r t}

theorem slot_width {r : ℝ} (hr : 0 < r) (t : ℝ) (u : ℝ) (hu : u ∈ slot r t)
    (v : ℝ) (hv : v ∈ slot r t) : |u-v| ≤ r := by
  have he : ⌊u/r⌋ = ⌊v/r⌋ := (show cell r u = cell r t from hu).trans
    (show cell r v = cell r t from hv).symm
  have hu₀ := Int.floor_le (u/r)
  have hu₁ := Int.lt_floor_add_one (u/r)
  rw [he] at hu₀ hu₁
  rw [← div_le_one hr,← abs_of_pos hr,← abs_div,sub_div,abs_le]
  constructor <;> linarith [Int.floor_le (v/r),Int.lt_floor_add_one (v/r)]

variable {V F K X Ω : Type*} [Fintype F] {m : ℕ}
  (Q : SplitTree V F) (o : V) (leaf : K → V) (g : F) (a b : K)
  (z : X → (Ω → Fin m) → F → ℝ) (tag : Set X) (r : ℝ)

def location (σ : Ω → Fin m) (x : X) :=
  Q.prediction leaf g a b (Q.radii o leaf (z x σ))

def eligible (σ : Ω → Fin m) (x : X) :=
  x ∈ tag ∧ Q.assigned o leaf g a b (z x σ) Set.univ

def sharing (σ : Ω → Fin m) (x y : X) :=
  Q.eligible o leaf g a b z tag σ x ∧ Q.eligible o leaf g a b z tag σ y ∧
  cell r (Q.location o leaf g a b z σ x) = cell r (Q.location o leaf g a b z σ y)

theorem clustered : Clustered (Q.sharing o leaf g a b z tag r) := by
  rintro σ x y w ⟨_,hy,he⟩ ⟨_,hw,hf⟩
  exact ⟨hy,hw,he.symm.trans hf⟩

theorem sharing_follows (hs : Q.side g (leaf a) ≠ Q.side g (leaf b)) :
    Q.follows o leaf g a b z (slot r) (Q.sharing o leaf g a b z tag r) := by
  rintro σ x y ⟨⟨_,sx,px,hx,he,_⟩,⟨_,sy,py,hy,hf,_⟩,hh⟩
  unfold location at hh
  rw [Q.prediction_eq hx hs he,Q.prediction_eq hy hs hf] at hh
  exact ⟨px (Q.u g),⟨sx,px,hx,he,rfl⟩,sy,py,hy,hf,hh.symm⟩

end KiwiLean.R412.SplitTree
