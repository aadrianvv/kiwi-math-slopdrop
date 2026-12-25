import KiwiLean.R398.TileBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Closed-hexagon digital support in the physical normalized plane -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R398.Arm KiwiLean.R404.Triangular

def hexTouch (R : ℝ) (S : Set ℂ) := {z : ℂ | ∃ w∈S, ∃ i : Site,
  (R:ℂ)*z ∈ tile i ∧ (R:ℂ)*w ∈ tile i}

theorem hexTouch_contains (R : ℝ) (S : Set ℂ) : S ⊆ hexTouch R S := by
  intro z hz
  obtain ⟨i,hi⟩ := tile_near ((R:ℂ)*z)
  exact ⟨z,hz,i,hi,hi⟩

theorem hexTouch_mesh {R : ℝ} (rp : 0<R) (S : Set ℂ) (z : ℂ) (hit : z∈hexTouch R S) :
    ∃ w∈S, dist z w ≤ 2/R := by
  obtain ⟨w,hw,i,hz,hv⟩ := hit
  refine ⟨w,hw,?_⟩
  have tri := dist_triangle ((R:ℂ)*z) (center i) ((R:ℂ)*w)
  have b := tile_bound hz; have c := tile_bound hv
  rw [dist_comm (center i) ((R:ℂ)*w)] at tri
  have bd : dist ((R:ℂ)*z) ((R:ℂ)*w) ≤ 2 := by linarith only [b,c,tri]
  rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos rp,← dist_eq_norm,mul_comm R,← le_div_iff₀ rp] at bd
  exact bd

#print axioms hexTouch_contains
#print axioms hexTouch_mesh
end KiwiLean.R404.RingTransfer
