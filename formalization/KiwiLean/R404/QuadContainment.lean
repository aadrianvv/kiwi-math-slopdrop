import KiwiLean.R404.QuadAxis

/-! Uniform mutual inclusions after any fixed shrinkage
for the actual tile realization of dilated rhombi. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem inner (n : ℕ) : core (n-2) ⊆ tileRegion (sites n) := by
  apply interior_maximal _ (core_open _)
  intro z hz
  obtain ⟨x,hx⟩ := tile_near z
  refine mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨?_,hx⟩⟩
  intro b
  have cmp := abs_le.mp (tile_coord hx b)
  have old := abs_lt.mp (hz b)
  exact_mod_cast (show |(axis b x:ℝ)| ≤ n by rw [abs_le];constructor <;> linarith)

theorem outer (n : ℕ) : tileRegion (sites n) ⊆ core (n+3) := by
  intro z hz b
  obtain ⟨x,hx⟩ := mem_iUnion.mp (interior_subset hz)
  obtain ⟨inX,hit⟩ := mem_iUnion.mp hx
  have cmp := abs_le.mp (tile_coord hit b)
  have old : |(axis b x:ℝ)| ≤ n := by exact_mod_cast inX b
  rw [abs_le] at old
  rw [abs_lt]
  constructor <;> linarith

theorem fits {c : ℝ} (cp : 0 < c) (cs : c < 1) {n j : ℕ}
    (big : 8/(1-c) ≤ n) (wide : 8/(1-c) ≤ j) :
    Fits (sites n) (sites j) (c*j/n) := by
  have den := sub_pos.mpr cs
  have np := (by positivity : 0 < 8/(1-c)).trans_le big
  have jp := (by positivity : 0 < 8/(1-c)).trans_le wide
  rw [div_le_iff₀ den] at big wide
  intro z hz
  apply inner
  intro b
  rw [coord_scale,abs_mul,abs_of_pos (by positivity : 0 < c*(j:ℝ)/n)]
  apply (mul_lt_mul_of_pos_left (outer _ hz b) (by positivity : 0 < c*(j:ℝ)/n)).trans_le
  rw [div_mul_eq_mul_div,div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_right big jp.le,mul_le_mul_of_nonneg_right wide np.le,
    mul_le_of_le_one_left jp.le cs.le,jp,np]

theorem nested : Nested sites (fun n => (n:ℝ)) := by
  intro c cp cs
  have big := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8/(1-c)))
  filter_upwards [big] with n hn j hj
  have high : 8/(1-c) ≤ (j:ℝ) := hn.trans (by exact_mod_cast hj)
  exact ⟨fits cp cs hn high,fits cp cs high hn⟩

#print axioms nested
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
