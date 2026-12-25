import KiwiLean.R404.Dec25CorridorMiddlePadding
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

/-! No joint regularity of two-radius critical arm probabilities is
needed. First choose the outer radius away from the jumps of
countably many rational inner-radius sections, then choose the inner
radius. At both choices arbitrary moving radii converge, not just
some hand-picked diagonal. The order of choices matches RingTests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter
open scoped Topology

theorem two_radius_continuity {F:ℝ→ℝ→ℝ}{ρ η:ℝ}(inc:∀x,Monotone (F x))
    (outer:∀q:ℚ,ContinuousAt (fun z=>F z q) ρ)(inner:ContinuousAt (F ρ) η):
    ContinuousAt (fun p:ℝ×ℝ=>F p.1 p.2) (ρ,η) :=by
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro l low
    obtain ⟨d,pd,approx⟩:=Metric.continuousAt_iff.mp inner _ (sub_pos.mpr low)
    obtain ⟨q,qa,qb⟩:=exists_rat_btwn (sub_lt_self η pd)
    have lq:l<F ρ (q:ℝ):=by
      have h:=approx (show dist (q:ℝ) η<d by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr qb)];linarith)
      rw [Real.dist_eq,abs_lt] at h
      linarith only [h.1]
    have big:ContinuousAt (fun x:ℝ×ℝ=>F x.1 q) (ρ,η):=by
      have proj:ContinuousAt (fun x:ℝ×ℝ=>x.1) (ρ,η):=continuous_fst.continuousAt
      exact (show ContinuousAt (fun z=>F z q) ((ρ,η):ℝ×ℝ).1 from outer q).comp proj
    have inn:ContinuousAt (fun x:ℝ×ℝ=>x.2) (ρ,η):=continuous_snd.continuousAt
    filter_upwards [big.eventually_const_lt lq,inn.eventually_const_lt qb] with x h a
    exact h.trans_le (inc x.1 a.le)
  · intro l high
    obtain ⟨d,pd,approx⟩:=Metric.continuousAt_iff.mp inner _ (sub_pos.mpr high)
    obtain ⟨q,qa,qb⟩:=exists_rat_btwn (lt_add_of_pos_right η pd)
    have ql:F ρ (q:ℝ)<l:=by
      have h:=approx (show dist (q:ℝ) η<d by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr qa)];linarith)
      rw [Real.dist_eq,abs_lt] at h
      linarith only [h.2]
    have big:ContinuousAt (fun x:ℝ×ℝ=>F x.1 q) (ρ,η):=by
      have proj:ContinuousAt (fun x:ℝ×ℝ=>x.1) (ρ,η):=continuous_fst.continuousAt
      exact (show ContinuousAt (fun z=>F z q) ((ρ,η):ℝ×ℝ).1 from outer q).comp proj
    have inn:ContinuousAt (fun x:ℝ×ℝ=>x.2) (ρ,η):=continuous_snd.continuousAt
    filter_upwards [big.eventually_lt_const ql,inn.eventually_lt_const qa] with x h a
    exact (inc x.1 a.le).trans_lt h

theorem regular_radii {ι:Type*}[Countable ι](F:ι→ℝ→ℝ→ℝ)
    (dec:∀i η,Antitone (fun ρ=>F i ρ η))(inc:∀i ρ,Monotone (F i ρ)):
    ∃ B:Set ℝ,B.Countable ∧ ∀ρ∉B, ∃ E:Set ℝ,E.Countable ∧
      ∀η∉E,∀i,ContinuousAt (fun p:ℝ×ℝ=>F i p.1 p.2) (ρ,η) :=by
  let B:=⋃i,⋃q:ℚ,{r:ℝ|¬ContinuousAt (fun x=>F i x q) r}
  refine ⟨B,countable_iUnion (fun i=>countable_iUnion
    (fun q=>(dec i (q:ℝ)).countable_not_continuousAt)),fun ρ hp=>?_⟩
  let E:=⋃i,{s:ℝ|¬ContinuousAt (F i ρ) s}
  refine ⟨E,countable_iUnion (fun i=>(inc i ρ).countable_not_continuousAt),fun η he i=>?_⟩
  apply two_radius_continuity (inc i)
  · exact fun q=>by_contra (fun bad=>hp (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨q,bad⟩⟩))
  exact by_contra (fun bad=>he (mem_iUnion.mpr ⟨i,bad⟩))

#print axioms two_radius_continuity
#print axioms regular_radii
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
