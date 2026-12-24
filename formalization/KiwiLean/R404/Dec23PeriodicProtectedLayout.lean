import KiwiLean.R404.Dec23PeriodicTagCharts
import KiwiLean.R404.Dec23PeriodicTaggedProduct
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau.TaggedLayout
open Set MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators
variable {ι:Type*}{N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)
include G

theorem sum_of_tags (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(I:Finset ι)(r:ι→ℕ)(v:ι→ι)
    (foreign:∀j∈I,j≠v j)(rs:∀j∈I,r j≤s)(positive:∀j∈I,0<r j){t:ℕ}(t2:2≤t)(fit:t≤4*s)
    (away:∀j,t+1<latticeDist x (u j))(off:∀j∈I,t+r j<latticeDist x (u j)):
    (quotientBits (Torus (2*N+1)) p).real (togetherFlag (modProjection (2*N+1)) u (modProjection (2*N+1) x))≤
      (siteLaw p).real {w|FourBox w x t}*∏j∈I,(siteLaw p).real (fullPlaneArm (u j) (r j)):=by
  let π:=modProjection (2*N+1)
  have central:masks (fun j=>boxAround (u j) (r j)) I⊆boxAround c (N/2):=by
    intro z h
    obtain ⟨j,h⟩:=mem_iUnion.mp h
    obtain ⟨hj,hz⟩:=mem_iUnion.mp h
    exact G.tag_patch (rs j hj) hz
  have sep(j:ι)(hj:j∈I):Disjoint (boxAround x t) (boxAround (u j) (r j)):=box_disjoint' (off j hj)
  refine tagged_four_price π u x p I r v t2 (fun j=>G.local_avoids_tag x hx j (by omega) (away j))
    (fun j hj=>G.far_tag_fibre (foreign j hj) (rs j hj)) ?_ positive (fun i hi j hj ne=>G.disjoint_tags ne (rs i hi) (rs j hj)) ?_ ?_
  · intro j hj y hy eq
    have conn:=G.big_chart x hx
    have self:x∈boxAround x t:=by simp [boxAround,latticeDist_self]
    have yx:y=x:=conn (Or.inr (G.tag_patch (rs j hj) hy)) (Or.inl ((show latticeDist x x≤t from self).trans (by omega))) eq
    exact Set.disjoint_left.mp (sep j hj) self (yx ▸ hy)
  · refine Set.disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨j,h⟩:=mem_iUnion.mp h
    obtain ⟨hj,hh⟩:=mem_iUnion.mp h
    exact Set.disjoint_left.mp (sep j hj) hz hh
  · apply (G.big_chart x hx).mono
    exact union_subset_union (fun z hz=>(show latticeDist x z≤t from hz).trans (by omega)) central

#print axioms sum_of_tags
end KiwiLean.R404.Triangular.PeriodicPlateau.TaggedLayout