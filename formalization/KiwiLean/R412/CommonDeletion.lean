import KiwiLean.R412.CellClearance

/-!
# R412: the one common deletion of (L9)

The weight budget is charged once per label, independently of the
number of cells. A full clearance retains at least 24/25 of its
height, and the scaled retained coordinates are s-Lipschitz.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Patch
open Threshold

variable {X Y I : Type*} (P : Patch X Y) (A : Family I X) (z : X)
  {θ s B K : ℝ} {x y : X} {j : Y}

def sample (i : I) := A.points i ∩ P.inside

def marks (θ : ℝ) : Marking I ℝ where
  labels := A.labels
  mass := A.mass
  lo i := P.lower z (P.sample A i) θ
  hi i := P.upper z (P.sample A i) θ

def paid (K : ℝ) :=
  ∃ d : I → ℝ, (∀ i ∈ A.labels, 0 ≤ d i) ∧
    (∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i, pdist P.metric x y ≤ d i) ∧
    ∑ i ∈ A.labels, A.mass i * d i ≤ 4*K

theorem marks_budget (hθ : 0 ≤ θ) (hp : P.paid A K) : (P.marks A z θ).Budget (4*K) := by
  obtain ⟨d,hd,hw,hb⟩ := hp
  refine ⟨A.nonnegative,fun _ _ => P.ordered z hθ _,le_trans ?_ hb⟩
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (P.mark_width z θ (hd i hi) inter_subset_right
    (fun x hx y hy => hw i hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1))
    (A.nonnegative _ hi)

def keep (θ B s : ℝ) := (P.marks A z θ).profile 0 θ B s

def height (θ B s : ℝ) (j : Y) (x : X) := P.keep A z θ B s (P.raw θ j x)

theorem keep_zero (hθ : 0 ≤ θ) (B s : ℝ) : P.keep A z θ B s 0 = 0 := by
  unfold keep Marking.profile Marking.trim
  rw [((P.marks A z θ).mesh hθ).below le_rfl,mul_zero]

theorem keep_mono (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) : Monotone (P.keep A z θ B s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (((P.marks A z θ).mesh hθ).increasing h) hs

theorem keep_lip (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B u v : ℝ) :
    |P.keep A z θ B s u - P.keep A z θ B s v| ≤ s * |u-v| := by
  unfold keep Marking.profile Marking.trim
  rw [← mul_sub,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (((P.marks A z θ).mesh hθ).lipschitz u v) hs

theorem height_range (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (x : X) :
    0 ≤ P.height A z θ B s j x ∧ P.height A z θ B s j x ≤ s*θ := by
  obtain ⟨hl,hu⟩ := ((P.marks A z θ).mesh hθ).range
    (B := B) (load := (P.marks A z θ).load) (P.raw θ j x)
  rw [sub_zero] at hu
  exact ⟨mul_nonneg hs hl,mul_le_mul_of_nonneg_left hu hs⟩

theorem height_lip (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (x y : X) :
    |P.height A z θ B s j x - P.height A z θ B s j y| ≤ s * pdist P.metric x y :=
  (P.keep_lip A z hθ hs B _ _).trans (mul_le_mul_of_nonneg_left (wall_lip _ _ _ _ _) hs)

theorem height_full (hθ : 0 < θ) (hk : 0 < K) (hs : 0 ≤ s) (hp : P.paid A K)
    (hx : P.raw θ j x = θ) :
    24*s*θ/25 ≤ P.height A z θ (100*K/θ) s j x := by
  let D := P.marks A z θ
  have H := P.marks_budget A z hθ.le hp
  have hB : 0 < 100*K/θ := by positivity
  have hh := (D.deletion hθ.le hB.le H.nonneg H.ordered 0 θ).trans H.total
  rw [show 4*K = 100*K/θ * (θ/25) by field_simp; ring] at hh
  have hh' := le_of_mul_le_mul_left hh hB
  have hz : D.trim 0 θ (100*K/θ) 0 = 0 := (D.mesh hθ.le).below le_rfl
  simp only [slice,min_self,min_eq_left hθ.le,min_eq_right hθ.le,hz,sub_self,sub_zero] at hh'
  rw [height,hx,show 24*s*θ/25 = s*(24*θ/25) by ring]
  exact mul_le_mul_of_nonneg_left (by change 24*θ/25 ≤ D.trim 0 θ (100*K/θ) θ; linarith) hs

end KiwiLean.R412.Bump.Patch
