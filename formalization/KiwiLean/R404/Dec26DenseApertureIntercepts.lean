import KiwiLean.R404.Dec23AreaContinuityLevels
import Mathlib.Topology.Algebra.Module.Cardinality

/-! A countable dense list of aperture intercepts may be fixed BEFORE
the common regular dilation is selected. Each intercept works at all
rational comparison dilations, and every subsequently chosen real scale
still has arbitrarily small positive apertures. No no-atoms assumption
on a component diameter, or on a designated unperturbed read. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set
open scoped ENNReal Classical
abbrev RationalInterval:={v:ℚ×ℚ // v.1<v.2}

theorem rational_intercepts {Ω J:Type*}[MeasurableSpace Ω][Countable J]
    (μ:Measure Ω)[SFinite μ](score:J→Ω→ℝ)(mf:∀j,Measurable (score j))(offset:J→ℝ):
    ∃t:RationalInterval→ℝ,
      (∀i,(i.val.1:ℝ)<t i ∧ t i<(i.val.2:ℝ)) ∧
      (∀i j,∀ᵐx ∂μ,score j x≠offset j+t i) ∧
      ∀ a h:ℝ,0<h→∃i,0<a+t i ∧ a+t i<h:=by
  let bad (j:J):Set ℝ:={t|0<μ {x|score j x-offset j=t}}
  have cb:(⋃j,bad j).Countable:=countable_iUnion (fun j=>Measure.countable_meas_level_set_pos ((mf j).sub_const _))
  have pick(i:RationalInterval):∃t:ℝ,t∈Ioo (i.val.1:ℝ) (i.val.2:ℝ) ∧ t∉⋃j,bad j:=by
    have ineq:(i.val.1:ℝ)<(i.val.2:ℝ):=by exact_mod_cast i.property
    obtain ⟨t,mt,ht⟩:=(cb.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ineq)
    exact ⟨t,ht,mt⟩
  choose t open' ok using pick
  refine ⟨t,open',?_,?_⟩
  · intro i j
    have Z:μ {x|score j x-offset j=t i}=0:=by
      by_contra nz
      exact ok i (mem_iUnion.mpr ⟨j,pos_iff_ne_zero.mpr nz⟩)
    apply ae_iff.mpr
    rw [←Z]
    congr 1
    ext x;change ¬score j x≠offset j+t i ↔ score j x-offset j=t i
    rw [not_not];constructor <;> intro H <;> linarith only [H]
  intro a h hp
  obtain ⟨p,lp,ph⟩:=exists_rat_btwn (show -a<h-a by linarith)
  obtain ⟨q,pq,qr⟩:=exists_rat_btwn ph
  let i:RationalInterval:=⟨(p,q),by exact_mod_cast pq⟩
  obtain ⟨l,r⟩:=open' i
  change (p:ℝ)<t i at l
  change t i<(q:ℝ) at r
  exact ⟨i,by linarith only [lp,l],by linarith only [r,qr]⟩

#print axioms rational_intercepts
end KiwiLean.R404.GPSRoom
end
