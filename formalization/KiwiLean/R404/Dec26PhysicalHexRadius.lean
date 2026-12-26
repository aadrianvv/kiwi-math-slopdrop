import KiwiLean.R404.Dec26HoneycombRadiusAlgebra
import KiwiLean.R404.Dec23GPSLocalTileFacts

/-! Exact geometry for the *actual* scaled equilateral lattice, including
translates of both row parities. The slit uses a vertical through a site,
not a putative midpoint of a slanted exposed edge. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.HexRadius
open Real Set Metric HoneycombRadius

def X (R:ℝ)(u:Plane)(i:Site):ℝ:=R*(u 0) - ((i.1:ℝ)+i.2/2)
def Y (R:ℝ)(u:Plane)(i:Site):ℝ:=R*(u 1) - Real.sqrt 3*i.2/2

private theorem coord0 (R:ℝ)(i:Site):scaled R i 0=R⁻¹*((i.1:ℝ)+i.2/2):=by
  simp [scaled,equilateral,PiLp.smul_apply,smul_eq_mul]
private theorem coord1 (R:ℝ)(i:Site):scaled R i 1=R⁻¹*(Real.sqrt 3*(i.2:ℝ)/2):=by
  simp [scaled,equilateral,PiLp.smul_apply,smul_eq_mul]
private theorem planeSq (u:Plane):‖u‖^2=(u 0)^2+(u 1)^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

theorem normalized_square {R:ℝ}(p:0<R)(u:Plane)(i v:Site):
    (R*dist u (scaled R (i+v)))^2 =
      (X R u i-((v.1:ℝ)+v.2/2))^2+(Y R u i-Real.sqrt 3*v.2/2)^2:=by
  rw [dist_eq_norm,mul_pow,planeSq,mul_add,←mul_pow,←mul_pow]
  change (R*(u 0-scaled R (i+v) 0))^2+(R*(u 1-scaled R (i+v) 1))^2=_
  rw [coord0,coord1]
  simp only [mul_sub,←mul_assoc,mul_inv_cancel₀ p.ne',one_mul,Prod.fst_add,
    Prod.snd_add,Int.cast_add,X,Y]
  ring

theorem at_origin {R:ℝ}(p:0<R)(u:Plane)(i:Site):
    (R*dist u (scaled R i))^2=(X R u i)^2+(Y R u i)^2:=by
  simpa only [add_zero,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_div,
    mul_zero,sub_zero] using normalized_square p u i 0

theorem sharp_radius {R:ℝ}(p:0<R){u:Plane}{i:Site}(h:u∈tile R i):
    dist u (scaled R i)≤(1/Real.sqrt 3)/R:=by
  let a:=X R u i
  let b:=Y R u i
  have cmp (m n:ℤ):a^2+b^2≤(a-((m:ℝ)+n/2))^2+(b-Real.sqrt 3*n/2)^2:=by
    have H:dist u (scaled R i)≤dist u (scaled R (i+(m,n))):=h _
    have H2:=(sq_le_sq₀ (mul_nonneg p.le dist_nonneg) (mul_nonneg p.le dist_nonneg)).mpr
      (mul_le_mul_of_nonneg_left H p.le)
    rw [at_origin p,normalized_square p u i (m,n)] at H2
    exact H2
  have e:=cmp 1 0;have w:=cmp (-1) 0
  have ne:=cmp 0 1;have sw:=cmp 0 (-1)
  have nw:=cmp (-1) 1;have se:=cmp 1 (-1)
  norm_num only [Int.cast_one,Int.cast_neg,Int.cast_zero,zero_div,add_zero,zero_add,mul_zero,
    mul_one,mul_neg,sub_zero] at e w ne sw nw se
  have hs:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  have ha:|a|≤1/2:=abs_le.mpr ⟨by nlinarith only [w],by nlinarith only [e]⟩
  have B:=circumradius_sq a b ha
    (abs_le.mpr ⟨by nlinarith only [sw,hs],by nlinarith only [ne,hs]⟩)
    (abs_le.mpr ⟨by nlinarith only [se,hs],by nlinarith only [nw,hs]⟩)
  have bd:(R*dist u (scaled R i))^2≤1/3:=(at_origin p u i).le.trans B
  apply (le_div_iff₀ p).mpr
  rw [mul_comm]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg p.le dist_nonneg) (Real.sqrt_nonneg _)) zero_le_one).mp
  rw [mul_pow,hs]
  nlinarith only [bd]

theorem vertical_no_dual {R:ℝ}(p:0<R){u:Plane}{i j:Site}
    (line:X R u i=0)(slit:|Real.sqrt 3*Y R u i|<1)(jmem:u∈tile R j):j=i:=by
  by_contra off
  let v:=j-i
  have vi:i+v=j:=by dsimp [v];abel
  have nz:v.1≠0 ∨ v.2≠0:=by
    by_contra! h
    have vz:v=0:=Prod.ext h.1 h.2
    rw [vz,add_zero] at vi
    exact off vi.symm
  have C:=clear_vertical nz slit
  have H:dist u (scaled R j)≤dist u (scaled R i):=jmem i
  rw [←vi] at H
  have H2:=(sq_le_sq₀ (mul_nonneg p.le dist_nonneg) (mul_nonneg p.le dist_nonneg)).mpr
    (mul_le_mul_of_nonneg_left H p.le)
  rw [normalized_square p u i v,at_origin p,line] at H2
  simp only [zero_pow (by decide : 2≠0),zero_add,zero_sub,neg_sq] at H2
  exact C.not_ge H2

#print axioms sharp_radius
#print axioms vertical_no_dual
end KiwiLean.R404.Triangular.GPSPlane.HexRadius
end
