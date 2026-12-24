import KiwiLean.R404.FillCell

/-! # The boundaries of the long-arm tests miss all small disks -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology

theorem gap_limit (gp : 0 < γ) (ep : 0 < e) (free : clean γ e y) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ∀ i ∈ Finset.univ.image (points γ n y), ∀ j ∈ Finset.univ.image (points γ n y), i ≠ j →
        latticeDist i j + ⌊a*meshRadius n⌋₊ < microRadius e (meshRadius n) ∨
        microRadius e (meshRadius n) + ⌊a*meshRadius n⌋₊ < latticeDist i j := by
  have one (i j : Fin k) : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      latticeDist (points γ n y i) (points γ n y j) + ⌊a*meshRadius n⌋₊ < microRadius e (meshRadius n) ∨
      microRadius e (meshRadius n) + ⌊a*meshRadius n⌋₊ < latticeDist (points γ n y i) (points γ n y j) := by
    let d := γ*dist (y i) (y j)
    have h : 0 < |d-e|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr (free i j)))
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with a pos small
    have ap : 0 < a := pos
    have limit : Tendsto (fun n => a*meshRadius n) atTop atTop := mesh_big.const_mul_atTop ap
    rcases (show d ≠ e from free i j).lt_or_gt with lo | hi
    · rw [abs_of_neg (sub_neg.mpr lo)] at small
      filter_upwards [limit.eventually (eventually_ge_atTop 1),
        (dist_limit gp y i j).eventually_lt_const (show d < e-2*a by linarith)] with n large near
      apply Or.inl
      have low := Nat.floor_le (mul_nonneg ap.le (mesh_pos n).le)
      have bound := Nat.lt_floor_add_one (e*meshRadius n)
      have far := (div_lt_iff₀ (mesh_pos n)).mp near
      apply lt_of_lt_of_le _ (le_max_right ..)
      apply (Nat.cast_lt (α:=ℝ)).mp
      rw [Nat.cast_add]
      linarith only [large,low,bound,far]
    rw [abs_of_pos (sub_pos.mpr hi)] at small
    filter_upwards [limit.eventually (eventually_ge_atTop 1),
      (dist_limit gp y i j).eventually_const_lt (show e+2*a < d by linarith)] with n large near
    apply Or.inr
    have low := Nat.floor_le (mul_nonneg ap.le (mesh_pos n).le)
    have far := (lt_div_iff₀ (mesh_pos n)).mp near
    have bound := Nat.floor_le (mul_nonneg ep.le (mesh_pos n).le)
    apply (Nat.cast_lt (α:=ℝ)).mp
    unfold microRadius
    rw [Nat.cast_add,Nat.cast_max,Nat.cast_one,← max_add_add_right]
    exact max_lt (by linarith only [far,large,low,mul_pos ep (mesh_pos n)])
      (by linarith only [far,low,bound])
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (one i)] with a h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with n all
  intro i hi j hj _
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hj
  exact all x z

#print axioms gap_limit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
