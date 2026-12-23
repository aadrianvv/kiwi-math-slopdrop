import KiwiLean.R404.Dec23TerminalBandRecovery
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! Reading a signed cluster-mass probe from an unqualified ordinary
finite connectivity predicate. A positive macroscopic span is detected
by two additional deterministic separated terminals. An exterior rim
may be included as an ordinary zero-weight cell. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open Finset Filter Set
open scoped BigOperators Classical Topology
variable {α β I:Type*} [Fintype β]

def separatedHit (sig:α→Finset β)(D:Finset (β×β))(a:α):Prop:=
  ∃q∈D,q.1∈sig a ∧ q.2∈sig a

omit [Fintype β] in
theorem hits_separated_iff (A:Finset α)(sig:α→Finset β)(D:Finset (β×β))(S:Finset β):
    Hits (A.filter (separatedHit sig D)) sig S ↔
      ∃q∈D,Hits A sig (insert q.1 (insert q.2 S)):=by
  constructor
  · rintro ⟨a,ha,sa⟩
    obtain ⟨aA,q,qd,lo,hi⟩:=mem_filter.mp ha
    exact ⟨q,qd,a,aA,insert_subset lo (insert_subset hi sa)⟩
  · rintro ⟨q,qd,a,ha,le⟩
    obtain ⟨lo,tail⟩:=insert_subset_iff.mp le
    obtain ⟨hi,Ss⟩:=insert_subset_iff.mp tail
    exact ⟨a,mem_filter.mpr ⟨ha,q,qd,lo,hi⟩,Ss⟩

def maximalObserved (H:Finset β→Prop):Finset (Finset β):=
  univ.powerset.filter fun S=>H S ∧ ∀T:Finset β,H T→S⊆T→T⊆S

def measuredProbe (H:Finset β→Prop)(m w:β→ℝ)(φ:ℝ→ℝ)(accept:Finset β→Bool):ℝ:=
  ∑S∈maximalObserved H,if accept S then (∑j∈S,w j)*φ (∑j∈S,m j) else 0

theorem measuredProbe_tendsto {l:Filter I}{h:I→Finset β→Prop}{H:Finset β→Prop}
    {m w:I→β→ℝ}{M W:β→ℝ}{φ:ℝ→ℝ}(cont:Continuous φ)(accept:Finset β→Bool)
    (read:∀S:Finset β,∀ᶠ i in l,h i S↔H S)
    (hm:∀j,Tendsto (fun i=>m i j) l (𝓝 (M j)))(hw:∀j,Tendsto (fun i=>w i j) l (𝓝 (W j))):
    Tendsto (fun i=>measuredProbe (h i) (m i) (w i) φ accept) l (𝓝 (measuredProbe H M W φ accept)):=by
  have stable:∀ᶠ i in l,h i=H:=by
    filter_upwards [Filter.eventually_all.mpr read] with i facts
    exact funext fun S=>propext (facts S)
  apply Tendsto.congr' _ (show Tendsto (fun i=>measuredProbe H (m i) (w i) φ accept) l _ from ?_)
  · filter_upwards [stable] with i eq
    rw [eq]
  · unfold measuredProbe
    apply tendsto_finsetSum
    intro S _
    by_cases keep:accept S=true
    · simp only [keep,ite_true]
      exact (tendsto_finsetSum _ (fun j _=>hw j)).mul
        (cont.continuousAt.tendsto.comp (tendsto_finsetSum _ (fun j _=>hm j)))
    · simp only [keep];exact tendsto_const_nhds

#print axioms hits_separated_iff
#print axioms measuredProbe_tendsto
end KiwiLean.R404.TerminalArea
end
