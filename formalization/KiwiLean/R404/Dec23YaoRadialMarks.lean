import KiwiLean.R404.Dec23YaoInnerSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Explicit boundary marks for the six physical Voronoi neighbors of zero.
The marks lie on the literal Cartesian unit square, in cyclic order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Classical Topology

theorem neighbor_norm_eq (i : Fin 6) : ‖center (neighbor i)‖ = 1 := by
  have nn : neighbor i ≠ 0 := by fin_cases i <;> norm_num [neighbor]
  exact le_antisymm ((center_norm _).trans_le (neighbor_near i)) (GPSRays.separated_center nn)

theorem neighbor_square_lower (i : Fin 6) : (2:ℝ)/3 ≤ square (center (neighbor i)) := by
  have hs : (4:ℝ)/3 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  fin_cases i <;> norm_num [square,center_re,center_im,neighbor,abs_div,abs_of_nonneg (Real.sqrt_nonneg (3:ℝ))] <;> linarith only [hs]

def radialMark (i : Fin 6) : ℂ := (square (center (neighbor i)))⁻¹ • center (neighbor i)

theorem radialMark_square (i : Fin 6) : square (radialMark i) = 1 := by
  have p : 0 < square (center (neighbor i)) := lt_of_lt_of_le (by norm_num) (neighbor_square_lower i)
  rw [radialMark,square_scale (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']

theorem radialMark_tile (i : Fin 6) : radialMark i ∈ tile (neighbor i) := by
  let c := center (neighbor i)
  have normc : ‖c‖ = 1 := neighbor_norm_eq i
  have lo : (2:ℝ)/3 ≤ square c := neighbor_square_lower i
  have hi : square c ≤ 1 := (square_le_norm c).trans normc.le
  have p : 0 < square c := lt_of_lt_of_le (by norm_num) lo
  have invhi : (square c)⁻¹ ≤ 3/2 := by
    rw [←one_div]
    exact (div_le_iff₀ p).mpr (by linarith only [lo])
  have invlo : 1 ≤ (square c)⁻¹ := by
    rwa [one_le_inv₀ p]
  have distbd : dist (radialMark i) c ≤ 1/2 := by
    rw [dist_eq_norm,show radialMark i - c = ((square c)⁻¹-1) • c by rw [radialMark,sub_smul,one_smul],
       norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr invlo),normc,mul_one]
    linarith only [invhi]
  intro t
  rcases eq_or_ne (neighbor i) t with rfl|ne
  · exact le_rfl
  · have tr := dist_triangle c (radialMark i) (center t)
    rw [dist_comm c (radialMark i)] at tr
    linarith only [tr,distbd,separated ne]

theorem nonzero_exterior_one {s : Site} (hs : s ≠ 0) : s ∈ exterior 1 := by
  by_cases h : 1 ≤ square (center s)
  · exact ⟨center s,center_tile s,h⟩
  · rcases (inner_square_sites s).mp (le_of_lt (lt_of_not_ge h)) with zero|⟨i,rfl⟩
    · exact (hs zero).elim
    · exact ⟨radialMark i,radialMark_tile i,(radialMark_square i).ge⟩

#print axioms radialMark_tile
#print axioms nonzero_exterior_one
end KiwiLean.R404.Triangular.Yao
