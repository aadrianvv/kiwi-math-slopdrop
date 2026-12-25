import KiwiLean.R404.Dec25CorridorCartesianClearance
import KiwiLean.R404.Dec25CorridorPhysicalRectangles

/-! No lattice separation or bounds need to be supplied uniformly:
both follow from the four macroscopic coordinate limits and one strict
gap between closed terminal rectangles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical

private theorem coord_budget (x z:Site){R:ℝ}(p:0<R):
    (z.1:ℝ)/R-x.1/R≤(latticeDist x z:ℝ)/R ∧
    (x.1:ℝ)/R-z.1/R≤(latticeDist x z:ℝ)/R ∧
    (z.2:ℝ)/R-x.2/R≤(latticeDist x z:ℝ)/R ∧
    (x.2:ℝ)/R-z.2/R≤(latticeDist x z:ℝ)/R:=by
  have t:z∈boxAround x (latticeDist x z):=le_refl (latticeDist x z)
  rw [boxAround_eq_prod] at t
  obtain ⟨⟨a,b⟩,c,d⟩:=t
  change x.1-(latticeDist x z:ℤ)≤z.1 at a
  change z.1≤x.1+(latticeDist x z:ℤ) at b
  change x.2-(latticeDist x z:ℤ)≤z.2 at c
  change z.2≤x.2+(latticeDist x z:ℤ) at d
  simp only [←sub_div,div_le_div_iff_of_pos_right p]
  exact ⟨by exact_mod_cast (show z.1-x.1≤(latticeDist x z:ℤ) by omega),
    by exact_mod_cast (show x.1-z.1≤(latticeDist x z:ℤ) by omega),
    by exact_mod_cast (show z.2-x.2≤(latticeDist x z:ℤ) by omega),
    by exact_mod_cast (show x.2-z.2≤(latticeDist x z:ℤ) by omega)⟩

theorem separated_port_limits (R:ℕ→ℝ)(rp:∀n,0 < R n)(P Q:ℕ→Rect)(a b c d:ℝ×ℝ)
   (pc:PortLimit R P a b)(qc:PortLimit R Q c d){g:ℝ}(gp:0<g)(gap:AxisGap a b c d g):
   ∃A:ℕ,∀ᶠ n in atTop,(P n).smallAt (R n) ((A:ℝ)-1) ∧ (Q n).smallAt (R n) ((A:ℝ)-1) ∧
       ∀x∈(P n).sites,∀z∈(Q n).sites,g/2<(latticeDist x z:ℝ)/R n:=by
  let w:=max (max (b.1-a.1) (b.2-a.2)) (max (d.1-c.1) (d.2-c.2))
  obtain ⟨A,hA⟩:=exists_nat_gt (w+1)
  have A0 (x:ℝ)(lx:x≤w):x<(A:ℝ)-1:=by linarith
  have p1:= (pc.xh.sub pc.xl).eventually_lt_const (A0 _ ((le_max_left ..).trans (le_max_left ..)))
  have p2:= (pc.yh.sub pc.yl).eventually_lt_const (A0 _ ((le_max_right ..).trans (le_max_left ..)))
  have q1:= (qc.xh.sub qc.xl).eventually_lt_const (A0 _ ((le_max_left ..).trans (le_max_right ..)))
  have q2:= (qc.yh.sub qc.yl).eventually_lt_const (A0 _ ((le_max_right ..).trans (le_max_right ..)))
  have orient:∀ᶠ n in atTop,
     g/2<((Q n).xlo:ℝ)/R n-(P n).xhi/R n ∨ g/2<((P n).xlo:ℝ)/R n-(Q n).xhi/R n ∨
     g/2<((Q n).ylo:ℝ)/R n-(P n).yhi/R n ∨ g/2<((P n).ylo:ℝ)/R n-(Q n).yhi/R n:=by
    rcases gap with h|h|h|h
    · exact ((qc.xl.sub pc.xh).eventually_const_lt (show g/2<c.1-b.1 by linarith)).mono (fun _ z=>.inl z)
    · exact ((pc.xl.sub qc.xh).eventually_const_lt (show g/2<a.1-d.1 by linarith)).mono (fun _ z=>.inr (.inl z))
    · exact ((qc.yl.sub pc.yh).eventually_const_lt (show g/2<c.2-b.2 by linarith)).mono (fun _ z=>.inr (.inr (.inl z)))
    · exact ((pc.yl.sub qc.yh).eventually_const_lt (show g/2<a.2-d.2 by linarith)).mono (fun _ z=>.inr (.inr (.inr z)))
  refine ⟨A,?_⟩
  filter_upwards [p1,p2,q1,q2,orient] with n a1 a2 a3 a4 direction
  refine ⟨⟨by simpa only [sub_div] using a1,by simpa only [sub_div] using a2⟩,
    ⟨by simpa only [sub_div] using a3,by simpa only [sub_div] using a4⟩,?_⟩
  rintro x ⟨xw,xe,xs,xn⟩ z ⟨zw,ze,zs,zn⟩
  have cv {i j:ℤ}(h:i≤j):(i:ℝ)/R n≤(j:ℝ)/R n:=div_le_div_of_nonneg_right (by exact_mod_cast h) (rp n).le
  obtain ⟨one,two,three,four⟩:=coord_budget x z (rp n)
  rcases direction with h|h|h|h
  · linarith only [h,cv zw,cv xe,one]
  · linarith only [h,cv xw,cv ze,two]
  · linarith only [h,cv zs,cv xn,three]
  · linarith only [h,cv xs,cv zn,four]

#print axioms separated_port_limits
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

