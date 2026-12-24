import KiwiLean.R404.Dec23GPSIndexedPatchRead
import KiwiLean.R404.Dec23GPSGateScores
import KiwiLean.R404.Dec23GPSOwnerAssignment

/-! Simultaneous fixed-hole component-graph read under ordinary, individually
matched macroscopic parents and overlap children. All phase information is
derived: both whole-child owners stabilize by containment and unique true
limiting ownership, and all open gate flags stabilize at regular apertures.
The finite truth table is for ONE physical component reaching every gate. -/
noncomputable section
open Real Set Relation Filter Function Metric TopologicalSpace
open scoped Classical Topology
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J V E I K X:Type*} [Finite V] [Finite E] [Finite I] [MetricSpace X]
theorem matched_patch_table {l:Filter K} [NeBot l]
    (loc:K→Site→X) (U:K→Set Site) (P:K→J→Set Site) (large:K→Set Site→Prop)
    (patch:V→J) (side₁ side₂:E→J)
    (sites:K→V→Set Site) (pieces:K→E→Set Site)
    (parent:K→V→NonemptyCompacts X) (child:K→E→NonemptyCompacts X)
    (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X)
    (lp:∀v,Tendsto (fun n=>parent n v) l (𝓝 (p v))) (lc:∀e,Tendsto (fun n=>child n e) l (𝓝 (c e)))
    (parentSets:∀ᶠ n in l,∀v,(parent n v:Set X)=loc n '' sites n v)
    (childSets:∀ᶠ n in l,∀e,(child n e:Set X)=loc n '' pieces n e)
    (left right:K→E→V)
    (own:∀ᶠ n in l,∀e,patch (left n e)=side₁ e ∧ patch (right n e)=side₂ e ∧
       pieces n e⊆sites n (left n e) ∩ sites n (right n e))
    (unique:∀e j k,patch j=patch k→c e≤p j→c e≤p k→j=k)
    (parents:∀ᶠ n in l,∀q,observedParent (U n) (P n) (large n) q↔∃v,(patch v,sites n v)=q)
    (children:∀ᶠ n in l,∀q,observedChild (U n) (P n) (large n) q↔∃e,(side₁ e,side₂ e,pieces n e)=q)
    (inject:∀ᶠ n in l,Injective (fun v=>(patch v,sites n v)))
    (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (nn:∀i x,0≤f i x) (t:I→ℝ)
    (reg:∀i v,GPSGate.score (f i) (cf i) (p v)≠t i):
    ∃σ τ:E→V,(∀e,patch (σ e)=side₁ e ∧ patch (τ e)=side₂ e ∧ c e≤p (σ e) ∧ c e≤p (τ e)) ∧
      ∀ᶠ n in l,reports (U n) (fun i=>{x|f i (loc n x)<t i}) (P n) (large n) ↔
        finiteRead σ τ (fun i v=>GPSGate.score (f i) (cf i) (p v)<t i):=by
  have contain:∀ᶠ n in l,∀e,child n e≤parent n (left n e) ∧ child n e≤parent n (right n e):=by
    filter_upwards [parentSets,childSets,own] with n a b O
    intro e
    change (child n e:Set X)⊆(parent n (left n e):Set X) ∧ (child n e:Set X)⊆(parent n (right n e):Set X)
    rw [b e,a _,a _]
    exact ⟨image_mono (fun _ z=>((O e).2.2 z).1),image_mono (fun _ z=>((O e).2.2 z).2)⟩
  have L:∀ᶠ n in l,∀e,patch (left n e)=side₁ e ∧ child n e≤parent n (left n e):=
    (own.and contain).mono (fun n H e=>⟨(H.1 e).1,(H.2 e).1⟩)
  have R:∀ᶠ n in l,∀e,patch (right n e)=side₂ e ∧ child n e≤parent n (right n e):=
    (own.and contain).mono (fun n H e=>⟨(H.1 e).2.1,(H.2 e).2⟩)
  obtain ⟨σ,lσ,_,stσ⟩:=GPSOwner.in_patch child parent c p lc lp patch side₁ left L
    (fun e j k ea eb=>unique e j k (ea.trans eb.symm))
  obtain ⟨τ,lτ,_,stτ⟩:=GPSOwner.in_patch child parent c p lc lp patch side₂ right R
    (fun e j k ea eb=>unique e j k (ea.trans eb.symm))
  refine ⟨σ,τ,fun e=>⟨(lσ e).1,(lτ e).1,(lσ e).2,(lτ e).2⟩,?_⟩
  have H:=GPSGate.center_gates loc sites parent p parentSets lp f cf nn t reg
  filter_upwards [parents,children,inject,own,stσ,stτ,H] with n par chi inj O ls rs hit
  rw [report_indexed (U n) _ (P n) (large n) (fun v=>(patch v,sites n v)) inj
    (fun e=>(side₁ e,side₂ e,pieces n e)) par chi (left n) (right n) O,ls,rs]
  have Q:(fun i v=>({x|f i (loc n x)<t i}∩sites n v).Nonempty)=
    (fun i v=>GPSGate.score (f i) (cf i) (p v)<t i):=funext (fun i=>funext (fun v=>propext (hit i v)))
  exact Q ▸ Iff.rfl

#print axioms matched_patch_table
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
