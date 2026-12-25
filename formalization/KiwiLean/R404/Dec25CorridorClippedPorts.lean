import KiwiLean.R404.Dec25CorridorCCKSoftReads
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! Child-bank clipping uses the *literal* integer comparisons, so an
empty boundary row cannot be silently promoted to a positive segment.
All four macroscopic edge limits commute with clipping even at
equalities; nonemptiness is checked separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical

def Rect.clip (P D:Rect):Rect:=⟨max P.xlo D.xlo,min P.xhi D.xhi,max P.ylo D.ylo,min P.yhi D.yhi⟩

theorem Rect.clip_sites (P D:Rect):(P.clip D).sites=P.sites∩D.sites:=by
  ext z;simp only [Rect.clip,Rect.sites,Set.mem_inter_iff,Set.mem_ofPred_eq,
    max_le_iff,le_min_iff];tauto
theorem Rect.clip_inside (P D:Rect):(P.clip D).inside D:=
  ⟨le_max_right ..,min_le_right ..,le_max_right ..,min_le_right ..⟩
theorem Rect.nonempty_iff (P:Rect):P.sites.Nonempty ↔ P.xlo≤P.xhi ∧ P.ylo≤P.yhi:=by
  refine ⟨fun ⟨z,l,r,d,u⟩=>⟨l.trans r,d.trans u⟩,fun ⟨a,b⟩=>⟨(P.xlo,P.ylo),le_rfl,a,le_rfl,b⟩⟩

theorem colourCross_clip (D P Q:Rect)(b:Bool):colourCross D.sites P.sites Q.sites b=
    colourCross D.sites (P.clip D).sites (Q.clip D).sites b:=by
  rw [Rect.clip_sites,Rect.clip_sites];ext u;constructor
  · rintro ⟨x,xt,y,yt,w⟩;exact ⟨x,⟨xt,w.1.1⟩,y,⟨yt,w.target_mem.1⟩,w⟩
  rintro ⟨x,xt,y,yt,w⟩;exact ⟨x,xt.1,y,yt.1,w⟩

def coordMax (a b:ℝ×ℝ):ℝ×ℝ:=(max a.1 b.1,max a.2 b.2)
def coordMin (a b:ℝ×ℝ):ℝ×ℝ:=(min a.1 b.1,min a.2 b.2)

private theorem div_transport_max (a b:ℤ){r:ℝ}(p:0<r):
    ((max a b:ℤ):ℝ)/r=max ((a:ℝ)/r) ((b:ℝ)/r):=by
  by_cases h:a≤b
  · rw [max_eq_right h,max_eq_right ((div_le_div_iff_of_pos_right p).mpr (by exact_mod_cast h))]
  have hh:b≤a:=le_of_not_ge h
  rw [max_eq_left hh,max_eq_left ((div_le_div_iff_of_pos_right p).mpr (by exact_mod_cast hh))]
private theorem div_transport_min (a b:ℤ){r:ℝ}(p:0<r):
    ((min a b:ℤ):ℝ)/r=min ((a:ℝ)/r) ((b:ℝ)/r):=by
  by_cases h:a≤b
  · rw [min_eq_left h,min_eq_left ((div_le_div_iff_of_pos_right p).mpr (by exact_mod_cast h))]
  have hh:b≤a:=le_of_not_ge h
  rw [min_eq_right hh,min_eq_right ((div_le_div_iff_of_pos_right p).mpr (by exact_mod_cast hh))]

theorem PortLimit.clip {R:ℕ→ℝ}(rp:∀n,0 < R n){P D:ℕ→Rect}{a b c d:ℝ×ℝ}
    (p:PortLimit R P a b)(u:PortLimit R D c d):
    PortLimit R (fun n=>(P n).clip (D n)) (coordMax a c) (coordMin b d):=by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Rect.clip,coordMax,div_transport_max _ _ (rp _)] using p.xl.max u.xl
  · simpa only [Rect.clip,coordMin,div_transport_min _ _ (rp _)] using p.xh.min u.xh
  · simpa only [Rect.clip,coordMax,div_transport_max _ _ (rp _)] using p.yl.max u.yl
  · simpa only [Rect.clip,coordMin,div_transport_min _ _ (rp _)] using p.yh.min u.yh

theorem empty_clipped_port {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)
    (D P Q:ℕ→Rect)(b:Bool)(cut:∀ᶠ n in atTop,((P n).clip (D n)).sites=∅ ∨ ((Q n).clip (D n)).sites=∅):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites b):=by
  apply eventCauchy_congr (B:=fun _=>∅) _ (eventCauchy_empty μ)
  filter_upwards [cut] with n nil;rw [colourCross_clip]
  apply eq_empty_iff_forall_notMem.mpr
  rintro ω ⟨x,hx,y,hy,_⟩
  rcases nil with no|no
  · rw [no] at hx;exact hx
  · rw [no] at hy;exact hy

#print axioms colourCross_clip
#print axioms PortLimit.clip
#print axioms empty_clipped_port
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
