import KiwiLean.R404.Dec25CorridorCollapsedRectangle
import KiwiLean.R404.Dec25CorridorPointBank
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! A sharp rectangular room whose two-dimensional kernel degenerates requires
no cluster convergence theorem. A longitudinally separated crossing pays
one ordinary arm; if the separation points across the collapsed width, the
two banks cannot even both be reached inside the room. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.GPSRoom
open scoped ENNReal Classical Topology

theorem colourCross_swap (D P Q:Set Site)(b:Bool):colourCross D P Q b=colourCross D Q P b:=by
  ext u;constructor <;> rintro ⟨x,xt,y,yt,path⟩ <;> exact ⟨y,yt,x,xt,path.symm⟩

private theorem cell_axis {D:Rect}{x:Site}(h:x∈D.sites)(s:Bool):
    D.axisLow s≤readAxis s x ∧ readAxis s x≤D.axisHigh s:=by
  cases s
  · exact ⟨h.1,h.2.1⟩
  exact h.2.2

private theorem no_transverse (D P Q:Rect)(s:Bool)
    (gap:D.axisHigh s-D.axisLow s<Q.axisLow s-P.axisHigh s):
    (⋃e:Bool,colourCross D.sites P.sites Q.sites e)=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hit
  obtain ⟨b,x,xp,y,yq,walk⟩:=mem_iUnion.mp hit
  have xlo:=(cell_axis walk.1.1 s).1
  have yhi:=(cell_axis walk.target_mem.1 s).2
  have px:=(cell_axis xp s).2
  have qy:=(cell_axis yq s).1
  omega

private theorem collapse_oriented (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D P Q:ℕ→Rect)(s t:Bool){g:ℝ}(gp:0<g)
    (thin:Tendsto (fun n=>(((D n).axisHigh t:ℝ)-(D n).axisLow t)/R n) atTop (𝓝 0))
    (space:∀ᶠ n in atTop,g<(((Q n).axisLow s:ℝ)-(P n).axisHigh s)/R n):
    Tendsto (fun n=>(siteLaw critical).real (⋃e:Bool,colourCross (D n).sites (P n).sites (Q n).sites e))
      atTop (𝓝 0):=by
  by_cases eq:t=s
  · subst t
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [thin.eventually_lt_const gp,space] with n a b
    have sep:(D n).axisHigh s-(D n).axisLow s<(Q n).axisLow s-(P n).axisHigh s:=by
      exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp (a.trans b)
    rw [no_transverse _ _ _ _ sep,measureReal_empty]
  have rev:t= !s:=by cases s <;> cases t <;> simp_all
  exact collapsed_leaf_price R rp inf D P Q s gp (rev ▸ thin) space

theorem thin_leaf_read {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {a b c d:ℝ×ℝ}(pc:PortLimit R P a b)(qc:PortLimit R Q c d)
    {g:ℝ}(gp:0<g)(gap:AxisGap a b c d g)(t:Bool)
    (thin:Tendsto (fun n=>(((D n).axisHigh t:ℝ)-(D n).axisLow t)/R n) atTop (𝓝 0))
    (col:Bool):eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  have arm (P' Q':ℕ→Rect)(s:Bool)(space:∀ᶠ n in atTop,g/2<(((Q' n).axisLow s:ℝ)-(P' n).axisHigh s)/R n):
      eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P' n).sites (Q' n).sites col):=
    cauchy_of_crossing_mass_zero μ F mp _ _ _ col (collapse_oriented R rp inf D P' Q' s t (half_pos gp) thin space)
  have sw:eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (Q n).sites (P n).sites col) →
      eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=
    eventCauchy_congr (Eventually.of_forall (fun n=>congrArg (fun A=>F n ⁻¹' A) (colourCross_swap ..)))
  rcases gap with h|h|h|h
  · apply arm P Q false
    simpa [Rect.axisHigh,Rect.axisLow,sub_div] using (qc.xl.sub pc.xh).eventually_const_lt (show g/2<c.1-b.1 by linarith)
  · apply sw;apply arm Q P false
    simpa [Rect.axisHigh,Rect.axisLow,sub_div] using (pc.xl.sub qc.xh).eventually_const_lt (show g/2<a.1-d.1 by linarith)
  · apply arm P Q true
    simpa [Rect.axisHigh,Rect.axisLow,sub_div] using (qc.yl.sub pc.yh).eventually_const_lt (show g/2<c.2-b.2 by linarith)
  apply sw;apply arm Q P true
  simpa [Rect.axisHigh,Rect.axisLow,sub_div] using (pc.yl.sub qc.yh).eventually_const_lt (show g/2<a.2-d.2 by linarith)

#print axioms thin_leaf_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

