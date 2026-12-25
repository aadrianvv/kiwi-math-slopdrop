import KiwiLean.R404.RingRoughRouteLower

/-! A choice of two intervening square rows with literal floor
roundings. The resolution multiplier is chosen after the positive
slack and before the approximation accuracy. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Filter
open scoped Classical Topology

def roadWidth (a : ℝ) (C m : ℕ) (N : ℝ) := ⌊a*N/(C*m:ℕ)⌋₊

theorem road_scales {i j u : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < u) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → ∀ᶠ N : ℝ in atTop,
      let r := roadWidth ((i+j)/2) C m N
      RoadScale (C*m) r (m*r) ⌊i*N⌋₊ (u*N) ∧ (C*m)*r ≤ ⌊j*N⌋₊ := by
  let a := (i+j)/2
  have ap : 0 < a := by unfold a; linarith
  have ia : i < a := by unfold a; linarith
  have aj : a < j := by unfold a; linarith
  have thin : 0 < min (a-i) ((u-4*a)/2) := by
    apply lt_min (by linarith); linarith
  obtain ⟨C,cp,bound⟩ := ((eventually_ge_atTop (4:ℕ)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop (a / min (a-i) ((u-4*a)/2))))).exists
  have pos : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  have cut := lt_min_iff.mp ((div_lt_iff₀ pos).mpr
    (by rw [mul_comm];exact (div_lt_iff₀ thin).mp bound) :
      a/C < min (a-i) ((u-4*a)/2))
  refine ⟨C,cp,?_⟩
  intro m big
  have first : 0 < a-i-a/C := by linarith only [cut.1]
  have last : 0 < u-4*a-2*(a/C) := by linarith only [cut.2]
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_const_mul_atTop_of_pos first).mpr tendsto_id |>.eventually
      (eventually_ge_atTop ((C*m:ℕ)+8:ℝ)),
    (tendsto_const_mul_atTop_of_pos last).mpr tendsto_id |>.eventually
      (eventually_ge_atTop (8:ℝ))] with N np left right
  let r := roadWidth a C m N
  let l := C*m
  have lp : 0 < (l:ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0<C) (by omega : 0<m)
  have low : (r:ℝ)*l ≤ a*N := (le_div_iff₀ lp).mp (Nat.floor_le (by positivity))
  have hi : a*N < ((r:ℝ)+1)*l := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)
  have cap : (↑(l*r):ℝ) ≤ a*N := by rw [Nat.cast_mul,mul_comm];exact low
  have height : (↑(m*r):ℝ) ≤ a/C*N := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm _ (C:ℝ)]
    simpa only [l,Nat.cast_mul,mul_assoc] using cap
  change (l:ℝ)+8 ≤ (a-i-a/C)*N at left
  change 8 ≤ (u-4*a-2*(a/C))*N at right
  have first' : ⌊i*N⌋₊+m*r+3 ≤ l*r := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul l,mul_comm (l:ℝ)]
    linarith only [hi,left,height,Nat.floor_le (mul_nonneg ip.le np.le)]
  have one : 1 ≤ r := by
    by_contra! h
    rw [show r=0 by omega,mul_zero] at first'
    omega
  have last' : 2*((2*(l*r)+m*r+3:ℕ):ℝ) < u*N-1 := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul 2,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [right,cap,height]
  have gap : 2*(m*r)+3 ≤ l*r := by
    have := Nat.mul_le_mul_right (m*r) cp
    have := Nat.mul_le_mul_right r big
    unfold l
    rw [mul_assoc]
    omega
  have fine : 2*r+2 ≤ m*r := by have := Nat.mul_le_mul_right r big; omega
  exact ⟨⟨one,fine,gap,first',last'⟩,Nat.le_floor (cap.trans (mul_le_mul_of_nonneg_right aj.le np.le))⟩

#print axioms road_scales
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
