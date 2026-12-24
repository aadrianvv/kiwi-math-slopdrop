import KiwiLean.R404.TriangularReservoirLargeScale

/-! Exact grid-floor arithmetic without any strip probability hypotheses. -/
namespace KiwiLean.R404.Triangular.RectPivotal
open Set Real
noncomputable section
theorem gridFloorEstimates (m : ℕ) {l : ℕ} (hl : 4000*(m+1)≤l) :
    let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
    20≤t ∧ 100*(m+1)*t≤l ∧ 2*l≤2000*(m+1)*(t/4) := by
  let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  have n0 : 0<m+1 := Nat.succ_pos _
  have n0R : 0<((m+1:ℕ):ℝ) := by exact_mod_cast n0
  have hL : 200*(m+1)≤l := (Nat.mul_le_mul_right _ (by norm_num : (200:ℕ)≤4000)).trans hl
  have hlow : (l:ℝ)/(200*((m+1:ℕ):ℝ))≤(t:ℝ) := floor_small_reservoir_scale n0 hL
  have h20r : (20:ℝ)≤(l:ℝ)/(200*((m+1:ℕ):ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H : (4000:ℝ)*((m+1:ℕ):ℝ)≤(l:ℝ) := by exact_mod_cast hl
    linarith only [H]
  have h20 : 20≤t := by exact_mod_cast h20r.trans hlow
  have hupper : (t:ℝ)≤(l:ℝ)/(100*((m+1:ℕ):ℝ)) := Nat.floor_le (by positivity)
  have ul : 100*(m+1)*t≤l := by
    have H := (le_div_iff₀ (by positivity : 0<100*((m+1:ℕ):ℝ))).mp hupper
    exact_mod_cast (show (100:ℝ)*((m+1:ℕ):ℝ)*(t:ℝ)≤l by simpa only [mul_comm] using H)
  have lu : l≤200*(m+1)*t := by
    have H := (div_le_iff₀ (by positivity : 0<200*((m+1:ℕ):ℝ))).mp hlow
    exact_mod_cast (show (l:ℝ)≤(200:ℝ)*((m+1:ℕ):ℝ)*(t:ℝ) by simpa only [mul_comm] using H)
  refine ⟨h20,ul,?_⟩
  calc
    2*l ≤ 2*(200*(m+1)*t) := Nat.mul_le_mul_left 2 lu
    _ = (400*(m+1))*t := by ring
    _ ≤ (400*(m+1))*(5*(t/4)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2000*(m+1)*(t/4) := by ring


end
end KiwiLean.R404.Triangular.RectPivotal
