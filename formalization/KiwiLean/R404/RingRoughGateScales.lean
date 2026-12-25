import KiwiLean.R404.RingRoughGatePrice

/-! Literal row locations, including floor errors. Around each mark
both rows and their entire test neighbourhoods lie outside every
single one of the painted squares. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Real GPSLocal GPSMarks
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

def gateWidth (a : ℝ) (m n : ℕ) := ⌊a*meshRadius n/(32*(m:ℝ))⌋₊

theorem gate_scales {e a δ : ℝ} (ap : 0 < a) (ae : 3*a ≤ e) (small : δ ≤ a/2)
    (dp : 0 < δ) {m : ℕ} (big : 4 ≤ m) :
    ∀ᶠ n in atTop, let R := meshRadius n; let r := gateWidth a m n
      Scales (32*m) r (m*r) ⌊δ*R⌋₊ (microRadius e R) ∧
        2*(32*m)*r + m*r ≤ ⌊3*a*R⌋₊ := by
  have large := (tendsto_const_mul_atTop_of_pos ap).mpr mesh_big
  filter_upwards [large.eventually (eventually_ge_atTop (128*(m:ℝ)+32))] with n high
  let R := meshRadius n
  let r := gateWidth a m n
  let s := ⌊δ*R⌋₊
  let t := microRadius e R
  have rp : 0 < R := mesh_pos _
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have cut : 0 < 32*(m:ℝ) := by positivity
  have low : (r:ℝ)*(32*m) ≤ a*R := (le_div_iff₀ cut).mp (Nat.floor_le (by positivity))
  have hi : a*R < ((r:ℝ)+1)*(32*m) := (div_lt_iff₀ cut).mp (Nat.lt_floor_add_one _)
  have floor : (s:ℝ) ≤ δ*R := Nat.floor_le (by positivity)
  have top : (⌊e*R⌋₊:ℝ) ≤ t := Nat.cast_le.mpr (le_max_right ..)
  have tm : e*R < (t:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le (by linarith only [top])
  change 128*(m:ℝ)+32 ≤ a*R at high
  have one : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega,Nat.cast_zero] at hi
    linarith only [high,hi,mp]
  have first : s + m*r + 3 ≤ 32*m*r := by
    exact_mod_cast (show (s:ℝ)+m*r+3 ≤ 32*(m:ℝ)*r by
      linarith only [floor,hi,high,mp,mul_le_mul_of_nonneg_right small rp.le])
  have last : 2*(32*m)*r + m*r + 3 ≤ t := by
    exact_mod_cast (show 2*(32*(m:ℝ))*r+m*r+3 ≤ (t:ℝ) by
      linarith only [low,high,mp,tm,mul_le_mul_of_nonneg_right ae rp.le])
  have total : 2*(32*m)*r + m*r ≤ ⌊3*a*R⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [low,high,mp]
  have step : 2*r+2 ≤ m*r := by have := Nat.mul_le_mul_right r big; omega
  have gap : 2*(m*r)+3 ≤ 32*m*r := by rw [mul_assoc]; omega
  exact ⟨⟨one,step,gap,first,last⟩,total⟩

theorem row_unpainted {k n r h s t L : ℕ} {f : Fin k → Site}
    (scale : Scales n r h s t) (inner : 2*n*r+h ≤ L)
    (sep : Spaced (Finset.univ.image f) (2*L+1)) (j : Fin k)
    (σ : Fin k → Bool) (ω : Config) :
    ∀ c ∈ row n r ∪ row (2*n) r,
      EqOn (shiftConfig (f j) ω) (shiftConfig (f j) (taggedPaint f s σ ω)) (boxAround c h) := by
  intro c hc x hx
  have axis : latticeDist 0 c = n*r ∨ latticeDist 0 c = 2*n*r :=
    (Finset.mem_union.mp hc).imp row_dist row_dist
  have near := upper hx
  have far := lower hx
  have min := scale.low
  rw [mul_assoc] at inner
  rw [mul_assoc] at axis
  have outside : f j + x ∈ paintExterior (Finset.univ.image f) s := by
    intro i hi hit
    have low : latticeDist i (f j+x) ≤ s := hit
    by_cases same : f j = i
    · rw [← same,origin_dist_moved] at low
      omega
    have big := sep _ (Finset.mem_image_of_mem f (Finset.mem_univ j)) i hi same
    have tri := latticeDist_triangle (f j) (f j+x) i
    rw [origin_dist_moved,latticeDist_comm (f j+x) i] at tri
    omega
  exact (ite_eq_left outside).symm

#print axioms gate_scales
#print axioms row_unpainted
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
