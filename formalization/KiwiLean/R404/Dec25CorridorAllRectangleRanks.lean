import KiwiLean.R404.Dec25CorridorThinLeaf
import KiwiLean.R404.Dec25CorridorRectSource

/-! No interior thickness is presumed of a leaf or of a terminal. Fixed
components are needed only when the actual room has a two-dimensional
limit, at one physical macroscopic diameter. A one-dimensional room costs
one ordinary arm; an inverted limiting interval is eventually empty. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.GPSRoom
open scoped ENNReal Classical Topology

theorem rectangle_all_ranks {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {l h a b c d:ℝ×ℝ}(dl:PortLimit R D l h)(pl:PortLimit R P a b)(ql:PortLimit R Q c d)
    {g:ℝ}(gp:0<g)(gap:AxisGap a b c d g)(col:Bool)
    (present:∀ᶠ n in atTop,(P n).inside (D n) ∧ (Q n).inside (D n) ∧ (P n).sites.Nonempty ∧ (Q n).sites.Nonempty)
    (src:∀o:ℝ×ℝ,aboutKernel o l h → FixedRectComponents μ F R o l h col (g/8)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  have xn:∀ᶠ n in atTop,((D n).xlo:ℝ)/R n≤(D n).xhi/R n:=by
    filter_upwards [present] with n inp
    obtain ⟨hl,hh,_,_⟩:=inp.1
    have low:=(Rect.nonempty_iff _).mp inp.2.2.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl.trans (low.1.trans hh)) (rp n).le
  have yn:∀ᶠ n in atTop,((D n).ylo:ℝ)/R n≤(D n).yhi/R n:=by
    filter_upwards [present] with n inp
    obtain ⟨_,_,hl,hh⟩:=inp.1
    have low:=(Rect.nonempty_iff _).mp inp.2.2.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl.trans (low.2.trans hh)) (rp n).le
  rcases (le_of_tendsto_of_tendsto dl.xl dl.xh xn).lt_or_eq with lx|eqx
  · rcases (le_of_tendsto_of_tendsto dl.yl dl.yh yn).lt_or_eq with ly|eqy
    · let o:ℝ×ℝ:=((l.1+h.1)/2,(l.2+h.2)/2)
      have good:aboutKernel o l h:=by
        change l.1<(l.1+h.1)/2 ∧ (l.1+h.1)/2<h.1 ∧ l.2<(l.2+h.2)/2 ∧ (l.2+h.2)/2<h.2
        constructor; · linarith
        constructor; · linarith
        constructor <;> linarith
      let lo:Bool→ℝ×ℝ:=fun j=>if j then c else a
      let hi:Bool→ℝ×ℝ:=fun j=>if j then d else b
      obtain ⟨V,fv,enc,wl,K,mk,B,mb,sim,law⟩:=src o good
      apply sharp_leaf_from_canonical_components μ F mp D P Q R rp inf col o l h good dl lo hi gp pl ql gap _ V fv enc wl K mk B mb sim law
      filter_upwards [present] with n ine
      exact ⟨ine.1,ine.2.1,((Rect.nonempty_iff _).mp ine.2.2.1).1,((Rect.nonempty_iff _).mp ine.2.2.1).2,(Rect.nonempty_iff _).mp ine.2.2.2⟩
    apply thin_leaf_read μ F mp D P Q R rp inf pl ql gp gap true _ col
    simpa [Rect.axisHigh,Rect.axisLow,sub_div,eqy] using dl.yh.sub dl.yl
  apply thin_leaf_read μ F mp D P Q R rp inf pl ql gp gap false _ col
  simpa [Rect.axisHigh,Rect.axisLow,sub_div,eqx] using dl.xh.sub dl.xl

#print axioms rectangle_all_ranks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
