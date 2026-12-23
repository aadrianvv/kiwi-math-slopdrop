import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! A child and its parent need not be disjoint from all other parents:
boundary points of critical clusters can touch. Only uniqueness of
*whole-child inclusion* is required, and this follows whenever its nonzero
area measure is carried by that child and the common part of two competing
parent supports has zero child area. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSOwner
variable {X J K:Type*} [MetricSpace X]

theorem closed_contains : IsClosed {z:NonemptyCompacts X×NonemptyCompacts X| z.1≤z.2}:=by
  have H:=isClosed_eq (NonemptyCompacts.lipschitz_sup (α:=X)).continuous (continuous_snd:Continuous (@Prod.snd (NonemptyCompacts X) (NonemptyCompacts X)))
  simpa only [sup_eq_right] using H

theorem no_false_parent {F:Filter K} {A B:K→NonemptyCompacts X} {a b:NonemptyCompacts X}
    (la:Tendsto A F (𝓝 a)) (lb:Tendsto B F (𝓝 b)) (no:¬a≤b):
    ∀ᶠ n in F,¬A n≤B n:=by
  exact (la.prodMk_nhds lb).eventually (closed_contains.isOpen_compl.mem_nhds no)

/-- Simultaneous stabilization for all local overlap components. No uniform
separation between the *sets* is required. -/
theorem parent_stabilizes [Finite J] {I:Type*} [Finite I] {F:Filter K}
    (A:K→I→NonemptyCompacts X) (B:K→J→NonemptyCompacts X) (a:I→NonemptyCompacts X) (b:J→NonemptyCompacts X)
    (la:∀i,Tendsto (fun n=>A n i) F (𝓝 (a i))) (lb:∀j,Tendsto (fun n=>B n j) F (𝓝 (b j)))
    (owner:K→I→J) (pre:∀ᶠ n in F,∀i,A n i≤B n (owner n i))
    (lim:I→J) (single:∀i j,j≠lim i→¬a i≤b j):
    ∀ᶠ n in F,owner n=lim:=by
  have all:∀ᶠ n in F,∀i j,j≠lim i→¬A n i≤B n j:=by
    apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
    by_cases h:j=lim i
    · exact Eventually.of_forall (fun _ n=>(n h).elim)
    · exact (no_false_parent (la i) (lb j) (single i j h)).mono (fun _ z _=>z)
  filter_upwards [all,pre] with n H P
  funext i;by_contra ne;exact H i (owner n i) ne (P i)

/-- A sufficient area criterion allows area-free graph reads; no random
nearcritical area measure appears in this assertion. -/
theorem unique_parent_of_child_mass [MeasurableSpace X] (a:NonemptyCompacts X) (b:J→NonemptyCompacts X)
    (m:Measure X) (pos:0<m (a:Set X)) (null:∀i j,i≠j→m ((b i:Set X)∩(b j:Set X))=0):
    ∀i j,a≤b i→a≤b j→i=j:=by
  intro i j I J;by_contra bad
  exact pos.not_ge ((measure_mono (show (a:Set X)⊆(b i:Set X)∩(b j:Set X) from fun _ h=>⟨I h,J h⟩)).trans_eq (null i j bad))

#print axioms parent_stabilizes
#print axioms unique_parent_of_child_mass
end KiwiLean.R404.GPSOwner
