import KiwiLean.R404.Dec23PeriodicTorusCharts
import KiwiLean.R404.Dec23ArmPriceReads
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
include G

theorem big_chart (x:Site)(hx:x∈boxAround c N):
    Set.InjOn (modProjection (2*N+1)) (boxAround x (4*s+1)∪boxAround c (N/2)):=by
  have n:=G.large
  have sp:=G.scale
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


#print axioms big_chart
#print axioms local_avoids_tag
end TaggedLayout
end KiwiLean.R404.Triangular.PeriodicPlateau