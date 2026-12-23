import KiwiLean.R404.Dec23GPSOwnerStability
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A weak-law version of the two-parent exclusion, without a common
Skorohod probability space. Containment has open metric collars,
macroscopic two-point span is an open event, and positive child mass
is handled by deterministic lower thresholds. All prelimit bounds may
therefore be proved on their own genuine Bernoulli lattice. -/
noncomputable section
open Real Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSOwner
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
def ownerGap (c p:NonemptyCompacts X):ℝ:=dist (c⊔p) p

theorem continuous_ownerGap:Continuous (fun q:NonemptyCompacts X×NonemptyCompacts X=>ownerGap q.1 q.2):=
  (NonemptyCompacts.lipschitz_sup (α:=X)).continuous.dist continuous_snd

theorem collar_points {c p:NonemptyCompacts X} {e:ℝ} (close:ownerGap c p<e) {x:X} (inC:x∈c):
    ∃y∈p,dist x y<e:=
  exists_dist_lt_of_hausdorffDist_lt (show x∈c⊔p from Or.inl inC) close
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (c⊔p).nonempty p.nonempty (c⊔p).isCompact.isBounded p.isCompact.isBounded)

theorem open_span (w:ℝ):IsOpen {c:NonemptyCompacts X|∃x∈(c:Set X),∃y∈(c:Set X),w<dist x y}:=by
  apply Metric.isOpen_iff.mpr
  rintro c ⟨x,hx,y,hy,sep⟩
  let e:=(dist x y-w)/4
  have ep:0<e:=by dsimp only [e];linarith
  refine ⟨e,ep,?_⟩
  rintro d near
  have close:dist c d<e:=by rw [dist_comm];exact Metric.mem_ball.mp near
  have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded c.nonempty d.nonempty c.isCompact.isBounded d.isCompact.isBounded
  obtain ⟨u,hu,distx⟩:=exists_dist_lt_of_hausdorffDist_lt hx close fin
  obtain ⟨v,hv,disty⟩:=exists_dist_lt_of_hausdorffDist_lt hy close fin
  refine ⟨u,hu,v,hv,?_⟩
  have T:=dist_triangle x u y;have Q:=dist_triangle u v y;rw [dist_comm v y] at Q
  dsimp only [e] at distx disty;linarith only [T,Q,distx,disty,sep]

variable [MeasurableSpace Y] [BorelSpace Y]
theorem weak_bills {I:Type*} {l:Filter I} [NeBot l] (p:I→ProbabilityMeasure Y) (μ:ProbabilityMeasure Y)
    (conv:Tendsto p l (𝓝 μ)) (bad:Set Y) (O:ℕ→Set Y) (opens:∀k,IsOpen (O k)) (fits:∀k,bad⊆O k)
    (q:ℕ→ℝ≥0∞) (zero:Tendsto q atTop (𝓝 0)) (pre:∀k,∀ᶠ n in l,(p n:Measure Y) (O k)≤q k):
    (μ:Measure Y) bad=0:=by
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds zero
  intro k
  refine ((measure_mono (fits k)).trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv (opens k))).trans ?_
  exact liminf_le_of_frequently_le (pre k).frequently

def ownerHalo (C:Y→NonemptyCompacts X) (P:Bool→Y→NonemptyCompacts X) (m:Y→ℝ)
    (r g e:ℝ):Set Y:={y|g<m y ∧ (∃x∈(C y:Set X),∃z∈(C y:Set X),r<dist x z) ∧
      ownerGap (C y) (P false y)<e ∧ ownerGap (C y) (P true y)<e}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem halo_open (C:Y→NonemptyCompacts X) (P:Bool→Y→NonemptyCompacts X) (m:Y→ℝ)
    (cc:Continuous C) (cp:∀j,Continuous (P j)) (cm:Continuous m) (r g e:ℝ):
    IsOpen (ownerHalo C P m r g e):=
  (isOpen_lt continuous_const cm).inter (((open_span (X:=X) r).preimage cc).inter
    ((isOpen_lt (continuous_ownerGap.comp (cc.prodMk (cp false))) continuous_const).inter
     (isOpen_lt (continuous_ownerGap.comp (cc.prodMk (cp true))) continuous_const)))

theorem weak_double_parent_null {I:Type*} {l:Filter I} [NeBot l]
    (p:I→ProbabilityMeasure Y) (μ:ProbabilityMeasure Y) (conv:Tendsto p l (𝓝 μ))
    (C:Y→NonemptyCompacts X) (P:Bool→Y→NonemptyCompacts X) (m:Y→ℝ)
    (cc:Continuous C) (cp:∀j,Continuous (P j)) (cm:Continuous m) (r g:ℝ)
    (e:ℕ→ℝ) (pos:∀k,0<e k) (q:ℕ→ℝ≥0∞) (zero:Tendsto q atTop (𝓝 0))
    (pre:∀k,∀ᶠ n in l,(p n:Measure Y) (ownerHalo C P m r g (e k))≤q k):
    (μ:Measure Y) {y|g<m y ∧ (∃x∈(C y:Set X),∃z∈(C y:Set X),r<dist x z) ∧
       C y≤P false y ∧ C y≤P true y}=0:=by
  apply weak_bills p μ conv _ _ (fun k=>halo_open C P m cc cp cm r g (e k)) _ q zero pre
  rintro k y ⟨big,span,left,right⟩
  exact ⟨big,span,by simpa only [ownerGap,sup_eq_right.mpr left,dist_self] using pos k,
    by simpa only [ownerGap,sup_eq_right.mpr right,dist_self] using pos k⟩

#print axioms weak_bills
#print axioms weak_double_parent_null
end KiwiLean.R404.GPSOwner
