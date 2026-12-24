import KiwiLean.R404.FillGeneric

/-! # Each exceptional disk fits in the cell of its center -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology

theorem axis (gp : 0 < γ) {x : ℝ} (xp : (↑⌊x⌋:ℝ) < x) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (n : ℕ) (z : ℤ),
      (z-⌊scale γ n*x⌋).natAbs ≤ ⌊a*meshRadius n⌋₊ →
      z/((↑⌊γ*meshRadius n⌋₊:ℤ)+1) = ⌊x⌋ := by
  have lp : 0 < x - (⌊x⌋:ℝ) := sub_pos.mpr xp
  have up : 0 < (⌊x⌋:ℝ)+1-x := sub_pos.mpr (Int.lt_floor_add_one _)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (mul_pos gp lp)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (mul_pos gp up)).filter_mono nhdsWithin_le_nhds] with a ap lo hi
  intro n z hz
  let c := (↑⌊γ*meshRadius n⌋₊:ℤ)+1
  let d := ⌊a*meshRadius n⌋₊
  have cp : 0 < c := by unfold c;omega
  have p := mesh_pos n
  have dp : (d:ℝ) ≤ a*meshRadius n :=
    Nat.floor_le (mul_nonneg (show 0 < a from ap).le p.le)
  have size : γ*meshRadius n < scale γ n := Nat.lt_floor_add_one _
  have low : ⌊x⌋ * c + d ≤ ⌊scale γ n*x⌋ := by
    rw [Int.le_floor]
    unfold c
    push_cast
    change (↑⌊x⌋:ℝ) * scale γ n + d ≤ _
    linarith only [dp,mul_lt_mul_of_pos_right lo p,mul_lt_mul_of_pos_right size lp]
  have high : ⌊scale γ n*x⌋ < (⌊x⌋+1)*c-d := by
    rw [Int.floor_lt]
    unfold c
    push_cast
    change _ < ((↑⌊x⌋:ℝ)+1)*scale γ n-d
    linarith only [dp,mul_lt_mul_of_pos_right hi p,mul_lt_mul_of_pos_right size up]
  change (z-⌊scale γ n*x⌋).natAbs ≤ d at hz
  apply le_antisymm
  · apply (Int.ediv_le_iff_le_mul cp).mpr
    rw [add_mul,one_mul] at high
    omega
  apply (Int.le_ediv_iff_mul_le cp).mpr
  omega

theorem single_cell (gp : 0 < γ) (inside : interior y) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (n : ℕ), ∀ i ∈ Finset.univ.image (points γ n y),
      ∀ z ∈ boxAround i ⌊a*meshRadius n⌋₊,
      cell ⌊γ*meshRadius n⌋₊ z = cell ⌊γ*meshRadius n⌋₊ i := by
  filter_upwards [eventually_all.mpr fun i => axis gp (inside i).1,
    eventually_all.mpr fun i => axis gp (inside i).2] with a left right
  intro n i hi z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  have m := max_le_iff.mp
    (show max (z.1-⌊scale γ n*(y j).1⌋).natAbs (z.2-⌊scale γ n*(y j).2⌋).natAbs
      ≤ ⌊a*meshRadius n⌋₊ from hz)
  unfold points scale
  rw [label_floor]
  simp only [cell,latticeFloorSite,one_mul,left j n z.1 m.1,right j n z.2 m.2]

#print axioms single_cell
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
