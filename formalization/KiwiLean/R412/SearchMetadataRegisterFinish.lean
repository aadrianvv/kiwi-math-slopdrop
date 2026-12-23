import KiwiLean.R412.SearchMetadataSetupFinish
import KiwiLean.R412.SearchMetadataWireCount
/-! Load both the value and cost of a physical length register. Fin
casts erase; the range generator takes the measured length itself.
The source input cardinal n is the original explicit integer argument. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
variable {A B:Type}
def tabAtSize (k measured d:ℕ) (H:measured=d) (f:Fin d→B×ℕ):DenseField d B×ℕ :=
  let v:=tabDense measured k (fun i=>f (i.cast H))
  (cast (congrArg (fun j=>DenseField j B) H) v.1,v.2)
theorem tabAtSize_spec (k measured d:ℕ) (H:measured=d) (f:Fin d→B×ℕ):
    tabAtSize k measured d H f=tabDense d k f:=by subst d;rfl
def tabByKeys (keys:FinBook A) (k:ℕ) (f:keys.Id→B×ℕ) :=
  let n:=wireLength keys.data;let v:=tabAtSize k n.1 keys.data.length (wireLength_eq keys.data).1 f
  (v.1,n.2+v.2+3)
theorem tabByKeys_result (keys:FinBook A) (k:ℕ) (f:keys.Id→B×ℕ):
    (tabByKeys keys k f).1=(tabDense keys.data.length k f).1 ∧
    (tabByKeys keys k f).2=(3*keys.data.length+1)+(tabDense keys.data.length k f).2+3 := by
  simp only [tabByKeys,tabAtSize_spec,(wireLength_eq ..).2,and_self]
open scoped Classical
noncomputable section
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h} {p p':Placement H b}
  (a:VerifierBooks p) (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k:ℕ)
  (rules:List (b.Cells×Option (b.Nodes×b.Nodes))) (sockets:p'.SocketDeck) (o:Fin n)
def measuredFinish :
    FinishArrays xs.data.length es.data.length a.gaps.data.length a.verts.data.length a.fresh.data.length n×ℕ :=
  let c:=tabByKeys es k (edgeCellAt a xs es k rules sockets o)
  let f:=tabByKeys a.gaps k (gapCellAt a xs k);let v:=tabByKeys a.verts k (a.nodeAt xs k)
  let i:=tabDense n k (fun u:Fin n=>a.sourceAt xs k u)
  (⟨c.1,f.1,v.1,i.1⟩,c.2+f.2+v.2+i.2+8)
theorem measuredFinish_eq :
    (measuredFinish a xs es k rules sockets o).1=(setupFinish a xs es k rules sockets o).1 := by
  simp only [measuredFinish,(tabByKeys_result ..).1,setupFinish,fillFinish]
theorem measuredFinish_cost :
    (measuredFinish a xs es k rules sockets o).2=(setupFinish a xs es k rules sockets o).2+
      (3*es.data.length+1)+(3*a.gaps.data.length+1)+(3*a.verts.data.length+1)+9 := by
  simp only [measuredFinish,(tabByKeys_result ..).2,setupFinish,fillFinish];omega
#print axioms tabByKeys_result
#print axioms measuredFinish_eq
#print axioms measuredFinish_cost
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
