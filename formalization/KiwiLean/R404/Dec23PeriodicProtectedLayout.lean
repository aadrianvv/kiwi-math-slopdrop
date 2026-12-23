import KiwiLean.R404.Dec23PeriodicTorusCharts
import KiwiLean.R404.Dec23PeriodicTaggedProduct
/-! Place all disjoint tag and pivotal windows on a true periodic lattice.
The tags lie in the interior, but the pivotal may lie anywhere in the
fundamental square. The proof never closes any boundary Bernoulli bit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

structure TaggedLayout {ι:Type*}(N s:ℕ)(c:Site)(u:ι→Site):Prop where
  scale:2≤s
  large:64*s≤N
  support:∀j,latticeDist c (u j)≤N/4
  apart:∀{i j:ι},i≠j→32*s<latticeDist (u i) (u j)

namespace TaggedLayout
variable {ι:Type*}{N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)

theorem big_chart (x:Site)(hx:x∈boxAround c N):
    Set.InjOn (modProjection (2*N+1)) (boxAround x (4*s+1)∪boxAround c (N/2)):=by
  have n:=G.large
  have d:latticeDist x c≤N:=by rw [latticeDist_comm];exact hx
  exact injective_on_two_charts x c (by omega) (by omega) (by omega)

theorem tag_patch {j:ι}{r:ℕ}(rs:r≤s):boxAround (u j) r⊆boxAround c (N/2):=by
  intro z hz
  have join:=latticeDist_triangle c (u j) z
  have small:=G.support j
  have large:=G.large
  change latticeDist (u j) z≤r at hz
  change latticeDist c z≤N/2
  omega

theorem tag_in_central (j:ι):u j∈boxAround c (N/2):=by
  change latticeDist c (u j)≤N/2
  have h:=G.support j
  omega

theorem disjoint_tags {i j:ι} (neq:i≠j){r t:ℕ}(rS:r≤s)(tS:t≤s):Disjoint (boxAround (u i) r) (boxAround (u j) t):=by
  have d:=G.apart neq
  exact box_disjoint' (by omega)

theorem far_tag_fibre {i j:ι}(neq:i≠j){r:ℕ}(rS:r≤s):
    Disjoint (boxAround (u i) r) ((modProjection (2*N+1)) ⁻¹' {modProjection (2*N+1) (u j)}):=by
  refine Set.disjoint_left.mpr ?_
  intro z h eq
  have close:Set.InjOn (modProjection (2*N+1)) (boxAround c (N/2)):=injective_on_ball c (by omega)
  have collapse:z=u j:=close (G.tag_patch rS h) (G.tag_in_central j) eq
  subst z
  have d:=G.apart neq
  change latticeDist (u i) (u j)≤r at h
  omega

theorem local_avoids_tag (x:Site)(hx:x∈boxAround c N)(j:ι){t:ℕ}(fit:t≤4*s+1)(dist:t<latticeDist x (u j)):
    Disjoint (boxAround x t) ((modProjection (2*N+1)) ⁻¹' {modProjection (2*N+1) (u j)}):=by
  refine Set.disjoint_left.mpr ?_
  intro z hz eq
  have y:z=u j:=(G.big_chart x hx) (Or.inl ((show latticeDist x z≤t from hz).trans fit)) (Or.inr (G.tag_in_central j)) eq
  exact dist.not_ge (y ▸ hz)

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
  apply tagged_four_price π u x p I r v t2 (fun j=>G.local_avoids_tag x hx j (by omega) (away j))
    (fun j hj=>G.far_tag_fibre (foreign j hj) (rs j hj)) _ positive (fun i hi j hj ne=>G.disjoint_tags ne (rs i hi) (rs j hj))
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

#print axioms big_chart
#print axioms sum_of_tags
end TaggedLayout
end KiwiLean.R404.Triangular.PeriodicPlateau