import KiwiLean.R404.Dec25CorridorRectangleFaces
import KiwiLean.R404.Dec25CorridorPhysicalScales
import KiwiLean.R404.Dec25CorridorHomotheticRooms
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A fixed continuous aperture on Cartesian physical coordinates for
every moving axial rectangle, including a limiting segment or point.
The positive slack may be chosen at any continuity value. Only a
strictly wider lattice dilation is used to absorb rounding. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Real Set KiwiLean.R404.GPSRoom
open scoped Topology

def rectGauge (a b z:ℝ×ℝ):ℝ:=max 0 (max (max (a.1-z.1) (z.1-b.1)) (max (a.2-z.2) (z.2-b.2)))

theorem continuous_rectGauge (a b:ℝ×ℝ):Continuous (rectGauge a b):=by unfold rectGauge;fun_prop

theorem rectGauge_lt {q:ℝ}(qp:0<q)(a b z:ℝ×ℝ):
    rectGauge a b z<q ↔ a.1-q<z.1 ∧ z.1<b.1+q ∧ a.2-q<z.2 ∧ z.2<b.2+q:=by
  simp only [rectGauge,max_lt_iff,qp,true_and]
  constructor
  · rintro ⟨⟨h,i⟩,j,k⟩;exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h,i,j,k⟩;exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

def cartAxes (z:ℝ×ℝ):ℝ×ℝ:=(z.1-z.2/sqrt 3, 2*z.2/sqrt 3)
def cartCenter (R:ℝ)(z:Site):ℝ×ℝ:=(((z.1:ℝ)+z.2/2)/R,(sqrt 3*z.2/2)/R)
theorem continuous_cartAxes:Continuous cartAxes:=by unfold cartAxes;fun_prop

theorem cart_axes_center (R:ℝ)(z:Site):cartAxes (cartCenter R z)=axialAt R z:=by
  have hn:sqrt 3≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Prod.ext
  · change ((z.1:ℝ)+z.2/2)/R-(sqrt 3*z.2/2/R)/sqrt 3=(z.1:ℝ)/R
    field_simp [hn];ring
  · change 2*(sqrt 3*z.2/2/R)/sqrt 3=(z.2:ℝ)/R
    field_simp [hn]

structure PortLimit (R:ℕ→ℝ)(B:ℕ→Rect)(a b:ℝ×ℝ):Prop where
  xl:Tendsto (fun n=>((B n).xlo:ℝ)/R n) atTop (𝓝 a.1)
  xh:Tendsto (fun n=>((B n).xhi:ℝ)/R n) atTop (𝓝 b.1)
  yl:Tendsto (fun n=>((B n).ylo:ℝ)/R n) atTop (𝓝 a.2)
  yh:Tendsto (fun n=>((B n).yhi:ℝ)/R n) atTop (𝓝 b.2)

private theorem axis_port_fit (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (l h:ℕ→ℤ){a b d q:ℝ}(lo:Tendsto (fun n=>(l n:ℝ)/R n) atTop (𝓝 a))
    (hi:Tendsto (fun n=>(h n:ℝ)/R n) atTop (𝓝 b))(qp:0<q)(qd:q<d):
    ∀ᶠ n in atTop,∀z:ℤ, (l n≤z ∧ z≤h n → a-q<(z:ℝ)/R n ∧ (z:ℝ)/R n<b+q) ∧
     (a-q<(z:ℝ)/R n ∧ (z:ℝ)/R n<b+q →
       l n-(cellsAt (R n) d:ℤ)≤z ∧ z≤h n+(cellsAt (R n) d:ℤ)):=by
  have g:=cellsAt_scaled R rp inf (qp.trans qd).le
  filter_upwards [lo.eventually_const_lt (show a-q<a by linarith),
    hi.eventually_lt_const (show b<b+q by linarith),
    (lo.sub g).eventually_lt_const (show a-d<a-q by linarith),
    (hi.add g).eventually_const_lt (show b+q<b+d by linarith)] with n ll hh lower upper z
  constructor
  · rintro ⟨x,y⟩
    exact ⟨ll.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast x) (rp n).le),
      (div_le_div_of_nonneg_right (by exact_mod_cast y) (rp n).le).trans_lt hh⟩
  rintro ⟨x,y⟩
  have lt0:(l n:ℝ)/R n-(cellsAt (R n) d:ℝ)/R n<(z:ℝ)/R n:=lower.trans x
  have lt1:(z:ℝ)/R n<(h n:ℝ)/R n+(cellsAt (R n) d:ℝ)/R n:=y.trans upper
  rw [←sub_div] at lt0;rw [←add_div] at lt1
  constructor
  · exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp lt0).le
  · exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp lt1).le

theorem soft_port_bracket (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (B:ℕ→Rect)(a b:ℝ×ℝ)(conv:PortLimit R B a b){q d:ℝ}(qp:0<q)(qd:q<d):
    ∀ᶠ n in atTop,(B n).sites ⊆ (cartCenter (R n)) ⁻¹' {z|rectGauge a b (cartAxes z)<q} ∧
      (cartCenter (R n)) ⁻¹' {z|rectGauge a b (cartAxes z)<q} ⊆ ((B n).grow (cellsAt (R n) d)).sites:=by
  filter_upwards [axis_port_fit R rp inf _ _ conv.xl conv.xh qp qd,
    axis_port_fit R rp inf _ _ conv.yl conv.yh qp qd] with n tx ty
  constructor
  · rintro z ⟨x,y,j,k⟩
    change rectGauge a b (cartAxes (cartCenter (R n) z))<q
    rw [cart_axes_center,rectGauge_lt qp]
    exact ⟨(tx z.1).1 ⟨x,y⟩ |>.1,(tx z.1).1 ⟨x,y⟩ |>.2,(ty z.2).1 ⟨j,k⟩⟩
  intro z hz
  change rectGauge a b (cartAxes (cartCenter (R n) z))<q at hz
  rw [cart_axes_center,rectGauge_lt qp] at hz
  exact ⟨(tx z.1).2 ⟨hz.1,hz.2.1⟩ |>.1,(tx z.1).2 ⟨hz.1,hz.2.1⟩ |>.2,(ty z.2).2 hz.2.2⟩

#print axioms rectGauge_lt
#print axioms cart_axes_center
#print axioms soft_port_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
