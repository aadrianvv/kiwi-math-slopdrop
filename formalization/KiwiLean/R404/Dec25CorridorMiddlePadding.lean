import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A point of a planar chart, however irregular the chart, is on a
moving affine coordinate level at at most one padding. Thus finitely
many side incidences may be removed at the same time as all countably
many probabilistic exceptions, after the marked points are fixed.
No rectifiability or zero area of a fixed chart boundary is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter
open scoped Topology

theorem regular_padding {ι:Type*} [Countable ι](v a b:ι→ℝ)(nonzero:∀i,b i≠0)
    {t u:ℝ}(gap:t<u)(S:Set ℝ)(small:S.Countable):
    ∃q∈Ioo t u,q∉S ∧ ∀i,v i≠a i+b i*q:=by
  let F:=range (fun i=>(v i-a i)/b i)
  have hc:(S∪F).Countable:=small.union (countable_range _)
  obtain ⟨q,hq,avoid⟩:= (hc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr gap)
  refine ⟨q,?_,?_,?_⟩
  · exact avoid
  · intro hs
    exact hq (Or.inl hs)
  intro i eq
  have E:(v i-a i)/b i=q:=by
    apply (div_eq_iff (nonzero i)).mpr
    rw [eq]
    ring
  have bad:q∈S∪F:=Or.inr ⟨i,E⟩
  exact hq bad

private theorem fixed_side {X:Type*}[TopologicalSpace X](f:X→ℝ)(hf:Continuous f)
    (z:X)(a:ℝ)(h:f z≠a):
    ∀ᶠ x in 𝓝 z, (f x≤a ↔ f z≤a) ∧ (a≤f x ↔ a≤f z):=by
  rcases h.lt_or_gt with lo|hi
  · filter_upwards [hf.continuousAt.eventually_lt_const lo] with x hx
    exact ⟨iff_of_true hx.le lo.le,iff_of_false hx.not_ge lo.not_ge⟩
  · filter_upwards [hf.continuousAt.eventually_const_lt hi] with x hx
    exact ⟨iff_of_false hx.not_ge hi.not_ge,iff_of_true hx.le hi.le⟩

theorem fixed_chart_collar {X:Type*}[TopologicalSpace X](f g:X→ℝ)(hf:Continuous f)
    (hg:Continuous g)(z:X)(l r w:ℝ)(lo:f z≠l)(hi:f z≠r)(edge:|g z|≠w):
    ∀ᶠ x in 𝓝 z, (l≤f x ∧ f x≤r ∧ |g x|≤w) ↔ (l≤f z ∧ f z≤r ∧ |g z|≤w):=by
  filter_upwards [fixed_side f hf z l lo,fixed_side f hf z r hi,
    fixed_side (fun x=>|g x|) hg.abs z w edge] with x H J K
  exact and_congr H.2 (and_congr J.1 K.1)

#print axioms regular_padding
#print axioms fixed_chart_collar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
