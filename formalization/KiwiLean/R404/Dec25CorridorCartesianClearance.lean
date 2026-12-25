import KiwiLean.R404.Dec25CorridorTerminalGauge

/-! The cluster cutoff in CCK is measured in Cartesian sup distance. A
gap of g between two axial rectangular ports still gives a genuine
physical cutoff g/4, after both ports are slightly thickened. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Real Set

def AxisGap (a b c d:ℝ×ℝ) (g:ℝ):Prop:=
  b.1+g≤c.1 ∨ d.1+g≤a.1 ∨ b.2+g≤c.2 ∨ d.2+g≤a.2

theorem axes_lipschitz (x y:ℝ×ℝ):
    |(cartAxes x).1-(cartAxes y).1|≤2*dist x y ∧
    |(cartAxes x).2-(cartAxes y).2|≤2*dist x y:=by
  have xh:|x.1-y.1|≤dist x y:=by rw [Prod.dist_eq,Real.dist_eq];exact le_max_left .. 
  have yh:|x.2-y.2|≤dist x y:=by rw [Prod.dist_eq];change _≤max _ |x.2-y.2|;exact le_max_right .. 
  have sp:1≤sqrt 3:=by norm_num
  have hdiv: |(x.2-y.2)/sqrt 3| ≤ dist x y:=by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) sp).trans yh
  constructor
  · have eq:(cartAxes x).1-(cartAxes y).1=(x.1-y.1)-(x.2-y.2)/sqrt 3:=by dsimp [cartAxes];ring
    rw [eq];exact (abs_sub ..).trans (by linarith only [xh,hdiv])
  · have eq:(cartAxes x).2-(cartAxes y).2=2*((x.2-y.2)/sqrt 3):=by dsimp [cartAxes];ring
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [hdiv]

theorem separated_apertures (a b c d:ℝ×ℝ){g q:ℝ}(gap:AxisGap a b c d g)(qp:0<q)(small:q<g/4)
    {x y:ℝ×ℝ}(hx:rectGauge a b (cartAxes x)<q)(hy:rectGauge c d (cartAxes y)<q):
    g/4≤dist x y:=by
  obtain ⟨lx,rx,ly,ry⟩:=(rectGauge_lt qp ..).mp hx
  obtain ⟨Lx,Rx,Ly,Ry⟩:=(rectGauge_lt qp ..).mp hy
  obtain ⟨bx,by'⟩:=axes_lipschitz x y
  obtain ⟨fx,gx⟩:=abs_le.mp bx;obtain ⟨fy,gy⟩:=abs_le.mp by'
  rcases gap with h|h|h|h <;> linarith

#print axioms axes_lipschitz
#print axioms separated_apertures
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
