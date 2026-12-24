import KiwiLean.R404.Dec23GPSBufferedAtlas
import KiwiLean.R404.Dec23GPSCanonicalPatchRead

/-! The two-sided ordinary finite-component read for independently
discretized parent and connector patches. Canonical geometric ownership
and all observation flags stabilize on the raw cluster records. No joint
law for the new configuration or cut/merge bits is assumed. -/
noncomputable section
open Real Set Relation Function Filter Metric TopologicalSpace
open scoped Classical Topology
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J V E I X K:Type*} [Finite V] [Finite E] [Finite I] [MetricSpace X]

theorem buffered_limit_read {l:Filter K} [NeBot l]
    (loc:K→Site→X) (ss:K→V→Set Site) (cs:K→E→Set Site)
    (parent:K→V→NonemptyCompacts X) (child:K→E→NonemptyCompacts X)
    (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X)
    (lp:∀v,Tendsto (fun n=>parent n v) l (𝓝 (p v))) (lc:∀e,Tendsto (fun n=>child n e) l (𝓝 (c e)))
    (parentSets:∀ᶠ n in l,∀v,(parent n v:Set X)=loc n '' ss n v)
    (childSets:∀ᶠ n in l,∀e,(child n e:Set X)=loc n '' cs n e)
    (patch:V→J) (s t:E→J) (left right:K→E→V)
    (own:∀ᶠ n in l,∀e,patch (left n e)=s e ∧ patch (right n e)=t e ∧ cs n e⊆ss n (left n e)∩ss n (right n e))
    (alone:∀e j k,patch j=patch k→c e≤p j→c e≤p k→j=k)
    (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (nn:∀i x,0≤f i x) (levels:I→ℝ)
    (reg:∀i v,GPSGate.score (f i) (cf i) (p v)≠levels i):
    ∀ᶠ n in l,finiteRead (left n) (right n) (fun i v=>({x|f i (loc n x)<levels i}∩ss n v).Nonempty) ↔
      canonicalPatchRead patch s t p c (fun i v=>GPSGate.score (f i) (cf i) (p v)<levels i):=by
  have contains:∀ᶠ n in l,∀e,child n e≤parent n (left n e) ∧ child n e≤parent n (right n e):=by
    filter_upwards [parentSets,childSets,own] with n a b O
    intro e
    change (child n e:Set X)⊆(parent n (left n e):Set X) ∧ (child n e:Set X)⊆(parent n (right n e):Set X)
    rw [b e,a _,a _]
    exact ⟨image_mono (fun _ z=>((O e).2.2 z).1),image_mono (fun _ z=>((O e).2.2 z).2)⟩
  have L:∀ᶠ n in l,∀e,patch (left n e)=s e ∧ child n e≤parent n (left n e):=
    (own.and contains).mono (fun n H e=>⟨(H.1 e).1,(H.2 e).1⟩)
  have R:∀ᶠ n in l,∀e,patch (right n e)=t e ∧ child n e≤parent n (right n e):=
    (own.and contains).mono (fun n H e=>⟨(H.1 e).2.1,(H.2 e).2⟩)
  obtain ⟨σ,lσ,_,stσ⟩:=GPSOwner.in_patch child parent c p lc lp patch s left L
    (fun e j k ea eb=>alone e j k (ea.trans eb.symm))
  obtain ⟨τ,lτ,_,stτ⟩:=GPSOwner.in_patch child parent c p lc lp patch t right R
    (fun e j k ea eb=>alone e j k (ea.trans eb.symm))
  have o:owners patch s t p c σ τ:=fun e=>⟨(lσ e).1,(lτ e).1,(lσ e).2,(lτ e).2⟩
  have H:=GPSGate.center_gates loc ss parent p parentSets lp f cf nn levels reg
  filter_upwards [stσ,stτ,H] with n sa sb hit
  rw [canonical_patch_iff patch s t p c σ τ o alone,sa,sb]
  have F:(fun i v=>({x|f i (loc n x)<levels i}∩ss n v).Nonempty)=
    (fun i v=>GPSGate.score (f i) (cf i) (p v)<levels i):=funext (fun i=>funext (fun v=>propext (hit i v)))
  exact F ▸ Iff.rfl

#print axioms buffered_limit_read
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
