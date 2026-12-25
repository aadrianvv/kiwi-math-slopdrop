import KiwiLean.R404.Dec25CorridorClippedPorts
import KiwiLean.R404.Dec25CorridorSeparationFromLimits
import KiwiLean.R404.Dec25CorridorSeamBudget

/-! Positive separation of two nonempty rectangular banks needs no
extra limiting orientation. If no pair of intervals is separated in
either coordinate, two independently chosen closest coordinate pairs
are a pair of genuine nearby sites. Applying this on a cofinal set of
meshes supplies one macroscopic gap, even if the orientation of a
particular finite witness varies. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set KiwiLean.R404.GPSRoom
open scoped Topology

private theorem close_integer_intervals {l r b t z:ℤ}(lr:l≤r)(bt:b≤t)(hn:0≤z)
    (lo:b≤r+z)(hi:l≤t+z):
    ∃x, l≤x ∧ x≤r ∧ ∃y,b≤y ∧ y≤t ∧ -z≤y-x ∧ y-x≤z:=by
  by_cases left:r<b
  · exact ⟨r,lr,le_rfl,b,le_rfl,bt,by omega,by omega⟩
  by_cases right:t<l
  · exact ⟨l,le_rfl,lr,t,bt,le_rfl,by omega,by omega⟩
  exact ⟨max l b,le_max_left ..,max_le lr (by omega),max l b,le_max_right ..,
    max_le (by omega) bt,by omega,by omega⟩

theorem finite_rectangle_gap (P Q:Rect)(pn:P.sites.Nonempty)(qn:Q.sites.Nonempty)(j:ℕ)
    (gap:∀x∈P.sites,∀y∈Q.sites,j<latticeDist x y):
    P.xhi+j<Q.xlo ∨ Q.xhi+j<P.xlo ∨ P.yhi+j<Q.ylo ∨ Q.yhi+j<P.ylo:=by
  by_contra! h
  obtain ⟨px,py⟩:=(Rect.nonempty_iff _).mp pn
  obtain ⟨qx,qy⟩:=(Rect.nonempty_iff _).mp qn
  obtain ⟨l,ml,mh,r,nl,nh,dlo,dhi⟩:=close_integer_intervals px qx (Int.natCast_nonneg j) h.1 h.2.1
  obtain ⟨b,bl,bh,t,tl,th,ylo,yhi⟩:=close_integer_intervals py qy (Int.natCast_nonneg j) h.2.2.1 h.2.2.2
  have far:=gap (l,b) ⟨ml,mh,bl,bh⟩ (r,t) ⟨nl,nh,tl,th⟩
  change j<max (r-l).natAbs (t-b).natAbs at far
  exact far.not_ge (max_le (by omega) (by omega))

theorem cofinal_rectangle_gap (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (P Q:ℕ→Rect){a b c d:ℝ×ℝ}(p:PortLimit R P a b)(q:PortLimit R Q c d)
    {g:ℝ}(gp:0<g)
    (space:∃ᶠ n in atTop,(P n).sites.Nonempty ∧ (Q n).sites.Nonempty ∧
      ∀x∈(P n).sites,∀y∈(Q n).sites,g<(latticeDist x y:ℝ)/R n):
    AxisGap a b c d (g/2):=by
  by_contra failure
  simp only [AxisGap,not_or,not_le] at failure
  let j:=fun n=>cellsAt (R n) (3*g/4)
  have cut:=cellsAt_scaled R rp inf (p:=3*g/4) (by linarith:0≤3*g/4)
  have test (u v:ℕ→ℤ)(l h:ℝ)(ul:Tendsto (fun n=>(u n:ℝ)/R n) atTop (𝓝 l))
      (vh:Tendsto (fun n=>(v n:ℝ)/R n) atTop (𝓝 h))(hl:h<l+g/2):
      ∀ᶠ n in atTop,v n≤u n+(j n:ℤ):=by
    filter_upwards [vh.eventually_lt (ul.add cut) (by linarith:l+(3*g/4)>h)] with n en
    change (v n:ℝ)/R n<(u n:ℝ)/R n+(j n:ℝ)/R n at en
    rw [←add_div] at en
    exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp en).le
  have good:=(test _ _ _ _ p.xh q.xl failure.1).and ((test _ _ _ _ q.xh p.xl failure.2.1).and
    ((test _ _ _ _ p.yh q.yl failure.2.2.1).and ((test _ _ _ _ q.yh p.yl failure.2.2.2).and
    (cut.eventually_lt_const (show 3*g/4<g by linarith)))))
  obtain ⟨n,nt,cl⟩:=(space.and_eventually good).exists
  have far (x:Site)(hx:x∈(P n).sites)(y:Site)(hy:y∈(Q n).sites):j n<latticeDist x y:=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp (cl.2.2.2.2.trans (nt.2.2 x hx y hy))
  exact (finite_rectangle_gap (P n) (Q n) nt.1 nt.2.1 (j n) far).elim (not_lt_of_ge cl.1)
    (fun z=>z.elim (not_lt_of_ge cl.2.1) (fun u=>u.elim (not_lt_of_ge cl.2.2.1) (not_lt_of_ge cl.2.2.2.1)))

#print axioms finite_rectangle_gap
#print axioms cofinal_rectangle_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


