import KiwiLean.R404.Dec24GPSPivotalWindowCore
import KiwiLean.R404.TriangularClockSquare
import KiwiLean.R404.TriangularPivotalColorSwap

/-!
# Comparing the two four-arm conventions in the elementary direction

Alternating arms from a single hexagon to the physical square of
radius 4k give two white and two black arms to graph-coordinate box
radius k. The opposite probability bound is not a set inclusion:
the latter test does not impose any cyclic order.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm Pivotal MeasureTheory Set Function
open scoped Classical
noncomputable section



private def groupColors (white : Bool) : Fin 2 ⊕ Fin 2 → Fin 4 :=
  if white then Sum.elim ![0,2] ![1,3] else Sum.elim ![1,3] ![0,2]

private theorem colors_injective (b : Bool) : Injective (groupColors b) := by
  rintro (i|i) (j|j) <;> cases b <;> fin_cases i <;> fin_cases j <;> norm_num [groupColors]

private theorem colors_match (b : Bool) (i : Fin 2 ⊕ Fin 2) :
    parityColor b (groupColors b i) = Sum.elim (fun _ => true) (fun _ => false) i := by
  rcases i with i|i <;> cases b <;> fin_cases i <;> rfl

theorem alternating_fourBox {k : ℕ} (hk : 1 ≤ k) :
    alternating (exterior (4*(k:ℝ))) ⊆ {ω | FourBox ω 0 k} := by
  rintro ω ⟨A⟩
  let f := groupColors A.first
  let start := fun i => neighbor (A.direction (f i))
  have small (i : Fin 2 ⊕ Fin 2) : latticeDist 0 (start i) ≤ 1 :=
    adjacent_latticeDist_le_one (neighbor_adjacent _)
  have stop (i : Fin 2 ⊕ Fin 2) : ∃ t, latticeDist 0 t = k ∧
      Walk (A.region (f i) ∩ boxAround 0 k) (start i) t := by
    obtain ⟨t,far,path⟩ := A.reaches (f i)
    have r : 4*(k:ℝ)-1 ≤ euclideanRadius t := (exterior_sandwich _).2 far
    have big : (k:ℝ) < latticeDist 0 t := by
      linarith only [r,euclideanRadius_le_two_latticeDist_zero t,
        show (1:ℝ) ≤ k by exact_mod_cast hk]
    have big' : k < latticeDist 0 t := by exact_mod_cast big
    exact walk_first_hit_radius_prefix path ((small i).trans hk) (not_le.mpr big')
  choose target endpt walk using stop
  refine ⟨⟨fun i => A.region (f i) ∩ boxAround 0 k,start,target,?_,?_,small,endpt,walk⟩⟩
  · intro i j ne
    exact (A.disjoint (fun h => ne (colors_injective A.first h))).mono
      inter_subset_left inter_subset_left
  intro i y hy
  have col := (A.colored (f i) y hy.1).2.trans (colors_match _ i)
  exact ⟨by cases i <;> exact col,hy.2⟩

theorem clock_le_box {k : ℕ} (hk : 1 ≤ k) : fourArm (4*(k:ℝ)) ≤ boxMass critical k := by
  rw [fourArm_eq (by linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk])]
  exact measureReal_mono (alternating_fourBox hk)

end
end KiwiLean.R404.Triangular.Clock
