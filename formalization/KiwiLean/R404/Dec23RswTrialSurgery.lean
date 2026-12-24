import KiwiLean.R404.Dec23HeavyRimGeometry
import KiwiLean.R404.TriangularSharedTrialReference
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.Dec23EuclideanMaxRadius
/-! An RSW-only arm-source comparison. One short crossing and one actual
surrounding ring suffice to splice *any* successful trial started in the
enlarged box onto the small continuum disk. No arm lower estimate, critical
amplitude rate, or nearcritical multi-arm comparison enters this argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set MeasureTheory HeavyRim RectPivotal
open scoped ENNReal NNReal Classical

def boxSource (R:ℝ)(c:Site)(H:ℕ)(z:PhysicalPlane)(b:ℝ):Set Config:=
  {w|OpenBetween w (boxAround c (8*H+2)) (locatedExterior R z b)}
theorem boxSource_inc (R:ℝ)(c:Site)(H:ℕ)(z:PhysicalPlane)(b:ℝ):IncreasingColors (boxSource R c H z b):=by
  rintro w v ⟨x,hx,y,hy,walk⟩ step
  exact ⟨x,hx,y,hy,walk.mono (fun site col=>step site col)⟩

private theorem close_bound {R C:ℝ}{c:Site}{z:PhysicalPlane}(R0:0<R)
    (close:dist (scaledEquilateral R c) z≤C/R){d:ℕ}{x:Site}(h:x∈boxAround c d):
    dist (scaledEquilateral R x) z≤(2*(d:ℝ)+C)/R:=by
  have P:euclideanRadius (x-c)≤2*(d:ℝ):=(euclideanRadius_le_two_siteRadius _).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show siteRadius (x-c)≤d from h)) (by norm_num))
  have D:=dist_triangle (scaledEquilateral R x) (scaledEquilateral R c) z
  rw [dist_scaledEquilateral_eq R0] at D
  exact D.trans ((add_le_add (div_le_div_of_nonneg_right P R0.le) close).trans_eq (add_div ..).symm)

theorem boxSource_reads {R C b:ℝ}{H:ℕ}{c:Site}{z:PhysicalPlane}(R0:0<R)
    (close:dist (scaledEquilateral R c) z≤C/R)(inside:2*((8*H+2:ℕ):ℝ)+C<b*R):
    ReadsColors (locatedDisk R z (b+R⁻¹)) (boxSource R c H z b):=by
  intro w v eq
  have term {x:Site}(hx:x∈boxAround c (8*H+2)):
      w∈locatedPointArm R x z b ↔ v∈locatedPointArm R x z b:=
    readsColors_locatedPointArm R0 ((close_bound R0 close hx).trans_lt ((div_lt_iff₀ R0).mpr inside)) eq
  have forms (u:Config):u∈boxSource R c H z b ↔ ∃x∈boxAround c (8*H+2),u∈locatedPointArm R x z b:=by
    constructor
    · rintro ⟨x,hx,y,hy,P⟩;exact ⟨x,hx,x,rfl,y,hy,P⟩
    · rintro ⟨x,hx,a,ha,y,hy,P⟩;have id:a=x:=Set.mem_singleton_iff.mp ha;exact ⟨a,id.symm ▸ hx,y,hy,P⟩
  rw [forms,forms]
  apply exists_congr
  intro x
  exact ⟨fun ⟨hx,h⟩=>⟨hx,(term hx).mp h⟩,fun ⟨hx,h⟩=>⟨hx,(term hx).mpr h⟩⟩

theorem actual_strip_splice {R C b:ℝ}{c:Site}{H:ℕ}{z:PhysicalPlane}(R0:0<R)
    (close:dist (scaledEquilateral R c) z≤C/R)(rounding:16*C≤H)(wide:1024≤H)(room:1600*(H:ℝ)≤b*R):
    boxSource R c H z b ∩ (openSurroundingCircuit c (36*H) ∩ horizontalRect c.1 c.2 (803*(H/11)) (H/11))
      ⊆locatedDiskArm R z ((H:ℝ)/(4*R)) b:=by
  rintro w ⟨⟨x,hx,y,hy,P⟩,⟨Q,hQ⟩,l,r,lhs,rhs,S⟩
  let n:=H/11
  have W:20≤36*H:=by omega
  have st:x∈Q.inside:=Q.inner_box_inside W (show latticeDist c x≤(36*H)/4 from
    (show latticeDist c x≤8*H+2 from hx).trans (by omega))
  have lx:l∈axisRectangle c.1 c.2 (803*n) n:=S.1.2
  have lbox:l∈boxAround c n:=by
    rw [boxAround_eq_prod]
    have low:=lx.2.1
    have hi:=lx.2.2
    change c.2≤l.2 at low
    change l.2≤c.2+(n:ℤ) at hi
    change (c.1- (n:ℤ)≤l.1 ∧ l.1≤c.1+(n:ℤ)) ∧ (c.2-(n:ℤ)≤l.2 ∧ l.2≤c.2+(n:ℤ))
    omega
  have lIn:l∈Q.inside:=Q.inner_box_inside W ((show latticeDist c l≤n from lbox).trans (by dsimp only [n];omega))
  have grow:11*(n:ℝ)≤H:=by exact_mod_cast (show 11*n≤H by dsimp only [n];omega)
  have lDisk:l∈locatedDisk R z ((H:ℝ)/(4*R)):=by
    apply (close_bound R0 close lbox).trans
    rw [div_le_div_iff₀ R0 (by positivity:0<4*R)]
    have bound:4*(2*(n:ℝ)+C)≤H:=by linarith only [rounding,grow,(Nat.cast_nonneg n:0≤(n:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right bound R0.le]
  have rOut:r∉Q.inside:=by
    intro hr
    have box:=Q.inside_subset_box hr
    rw [boxAround_eq_prod] at box
    have up:=box.1.2
    change r.1≤c.1+((36*H:ℕ):ℤ) at up
    change r.1=c.1+((803*n:ℕ):ℤ) at rhs
    dsimp only [n] at rhs;omega
  have yOut:y∉Q.inside:=by
    intro yIn
    have upb:=close_bound R0 close (Q.inside_subset_box yIn)
    have lo:b≤dist (scaledEquilateral R y) z:=hy
    have UU: b*R≤2*((36*H:ℕ):ℝ)+C:=(le_div_iff₀ R0).mp (lo.trans upb)
    push_cast at UU
    have pos:0<(H:ℝ):=by exact_mod_cast (show 0<H by omega)
    linarith only [UU,rounding,room,pos]
  have a:=reach_tip Q hQ lIn rOut (S.mono inter_subset_left)
  have d:=reach_tip Q hQ st yOut P
  exact ⟨l,lDisk,y,hy,(a.trans d.symm).trans P⟩

#print axioms actual_strip_splice
end KiwiLean.R404.Triangular.PlaneFusion