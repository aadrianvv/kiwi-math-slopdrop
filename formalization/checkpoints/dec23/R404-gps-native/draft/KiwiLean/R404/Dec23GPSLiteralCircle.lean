import KiwiLean.R404.Dec23GPSFixedGridKeep

/-! Exact fixed-circle meaning of the cofinal pivotal retention mask, even
when the annulus center is not a lattice point. All of the hexagon is
rescaled, not just its center. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal.Absolute
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile Clock
private theorem sum_center (z w:Site):center (z+w)=center z+center w:=by
  apply Complex.ext
  · change equilateral (z+w) 0=equilateral z 0+equilateral w 0;rw [equilateral_add];rfl
  change equilateral (z+w) 1=equilateral z 1+equilateral w 1;rw [equilateral_add];rfl
private theorem move_hex (z t:Site) (u:ℂ):center z+u∈tile (z+t) ↔ u∈tile t:=by
  constructor
  · intro h q;simpa only [sum_center,dist_add_left] using h (z+q)
  intro h q
  have H:=h (-z+q)
  have he:center q=center z+center (-z+q):=by rw [←sum_center,add_neg_cancel_left]
  change dist (center z+u) (center (z+t)) ≤ dist (center z+u) (center q)
  rw [sum_center,he,dist_add_left,dist_add_left];exact H

theorem rim_at_fixed_circle {R:ℝ} (rp:0<R) (c:ℂ) (v:ℝ) (i j:Site):
    j∈rim (center i-R • c) (v*R) ↔ ∃y∈tile (i+j),‖R⁻¹ • y-c‖=v:=by
  have sc (y:ℂ):‖R⁻¹ • y-c‖=v ↔ ‖y-R • c‖=v*R:=by
    have eq:R⁻¹ • (y-R • c)=R⁻¹ • y-c:=by rw [smul_sub,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
    rw [←eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul,div_eq_iff rp.ne']
  constructor
  · rintro ⟨u,hu,H⟩;refine ⟨center i+u,(move_hex i j u).mpr hu,(sc _).mpr ?_⟩
    simpa only [sub_add_eq_add_sub] using H
  · rintro ⟨y,hy,eq⟩
    refine ⟨-center i+y,(move_hex i j _).mp (by simpa only [add_neg_cancel_left] using hy),?_⟩
    rw [show center i-R • c+(-center i+y)=y-R • c by abel]
    exact (sc y).mp eq

#print axioms rim_at_fixed_circle
end KiwiLean.R404.Triangular.GPSLocal.Absolute
