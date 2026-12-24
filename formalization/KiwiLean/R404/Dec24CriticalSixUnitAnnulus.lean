import KiwiLean.R404.Dec24CriticalSixAtOrigin
/-! An ordinary critical six-arm estimate at the origin with *one* fixed
outer physical radius suffices. The mesh changes from 1/R to 1/(vR).
This is exact equality of observations on the same integer lattice labels,
not an appeal to convergence of raw arm events across a moving annulus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
open scoped ENNReal Topology
private theorem round_radius (R:ℝ)(rp:0<R)(x:Site):dist (scaledEquilateral R x) (scaledEquilateral R 0) =
    R⁻¹*euclideanRadius x := by
  have h:equilateral 0=0:=norm_eq_zero.mp euclideanRadius_zero
  simp [scaledEquilateral,h,norm_smul,Real.norm_eq_abs,abs_of_pos rp,euclideanRadius]
private theorem divide_walk {d e:Site→ℝ}{u v:ℝ}{S:Set Site}(vp:0<v)(eq:∀ x,e x=d x/v)
    (w:CrossBand d u v S):CrossBand e (u/v) 1 S := by
  obtain ⟨a,x,y,b,am,bm,sm,la,l,r,path⟩:=w
  refine ⟨a,x,y,b,am,bm,?_,?_,l,r,path.mono ?_⟩
  · rw [eq];exact div_le_div_of_nonneg_right sm vp.le
  · rw [eq];exact (one_le_div vp).mpr la
  · rintro z ⟨s,low,hi⟩
    refine ⟨s,?_,?_⟩ <;> rw [eq]
    · exact (div_lt_div_iff_of_pos_right vp).mpr low
    · exact (div_lt_one vp).mpr hi

theorem six_at_unit_disk {C β:ℝ}
    (unit:∀a:ℝ,0<a→a<1→∀ᶠ R:ℝ in atTop,
     (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ C*a^(2+β)) :
    CriticalSix C β := by
  apply critical_six_of_origin
  intro u v up lt
  have vp:=up.trans lt
  have map:Tendsto (fun R:ℝ=>v*R) atTop atTop := tendsto_id.const_mul_atTop vp
  filter_upwards [map.eventually (unit (u/v) (div_pos up vp) ((div_lt_one vp).mpr lt)),eventually_gt_atTop (0:ℝ)] with R est rp
  apply le_trans _ est
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨colors,V,ct,cf,dis,col,arms⟩
  refine ⟨colors,V,ct,cf,dis,col,fun i=>divide_walk vp (fun x=>?_) (arms i)⟩
  rw [round_radius _ (mul_pos vp rp),round_radius _ rp]
  field_simp [rp.ne',vp.ne']
#print axioms six_at_unit_disk
end KiwiLean.R404.Triangular.OrdinaryArms
