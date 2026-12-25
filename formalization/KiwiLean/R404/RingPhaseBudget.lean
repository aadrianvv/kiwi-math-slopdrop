import KiwiLean.R398.PeelChord
/-! # Picking a nonzero exhaustion thickness for a given mark accuracy -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Complex Boundary
theorem phase_budget {t δ b:ℝ} (_tp:0<t) (small:t<1) (dp:0<δ) (bp:0<b):
    ∃u:ℝ,t<u ∧ u<1 ∧ u-t<δ ∧ 2*π*(2*u*(u-t))<b*δ^2:=by
  let M:=min 1 (min (t+δ) (t+(b*δ^2)/(4*π)))
  have gap:t<M:=lt_min small (lt_min (by linarith) (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨u,tu,um⟩:=exists_between gap
  have us:u<1:=um.trans_le (min_le_left ..)
  have st:u<t+δ:=um.trans_le ((min_le_right ..).trans (min_le_left ..))
  have pr:u<t+(b*δ^2)/(4*π):=um.trans_le ((min_le_right ..).trans (min_le_right ..))
  have rate:(u-t)*(4*π)<b*δ^2:=(lt_div_iff₀ (by positivity : 0<4*π)).mp (by linarith only [pr])
  have gain:0≤(u-t)*(4*π):=mul_nonneg (sub_nonneg.mpr tu.le) (by positivity)
  exact ⟨u,tu,us,by linarith only [st],(show 2*π*(2*u*(u-t))=(u-t)*(4*π)*u by ring).trans_lt
    ((mul_le_of_le_one_right gain us.le).trans_lt rate)⟩
theorem phase_move {u t a θ b:ℝ} (tp:0≤t) (tu:t≤u) (t1:t≤1) (loc:θ∈Icc a (a+b)):
    dist ((u:ℂ)*direction θ) ((t:ℂ)*direction a)≤u-t+b:=by
  have angle:dist (direction θ) (direction a)≤b:=
    (Boundary.upper θ a).trans (by rw [abs_of_nonneg (sub_nonneg.mpr loc.1)];linarith only [loc.2])
  have d1:dist ((u:ℂ)*direction θ) ((t:ℂ)*direction θ)=u-t:=by
    rw [dist_eq_norm,←sub_mul,norm_mul,Boundary.unit,mul_one,←Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr tu)]
  have d2:dist ((t:ℂ)*direction θ) ((t:ℂ)*direction a)≤b:=by
    rw [dist_eq_norm,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tp,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t1).trans angle
  exact (dist_triangle ..).trans (add_le_add d1.le d2)
#print axioms phase_budget
#print axioms phase_move
end KiwiLean.R398.Arm.Transform.Stop.Peel
