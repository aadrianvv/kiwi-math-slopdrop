import KiwiLean.R418.StronglyMinimalOrbitGeometry
import KiwiLean.R418.CountableTrace
/-! Genuine finite-parameter/cofinite-orbit transfer to an actual countable orbit trace. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset
variable {α:Type*}
/-- The countable orbit trace retains actual strong minimality over every finite
parameter set, by lining up the one varying point and the complete named tuple at once. -/
theorem one_generic_on_trace {G:Subgroup (Equiv.Perm α)} (T:OrbitTrace G) (sm:OneGenericOrbit G) :
    OneGenericOrbit (traceAction G T.carrier) := by
  classical
  intro D
  let e:T.carrier↪α:=Function.Embedding.subtype _
  obtain ⟨E,cof⟩:=sm (D.map e)
  let Z:=E.preimage e e.injective.injOn
  refine ⟨Z,?_⟩
  intro x xf y yf
  obtain ⟨g,fg,xy⟩:=cof x.val (fun h=>xf (Finset.mem_preimage.mpr h)) y.val (fun h=>yf (Finset.mem_preimage.mpr h))
  let address:=D.equivFin
  let param (j:Fin D.card):T.carrier:=(address.symm j).val
  let a:Fin (D.card+1)→T.carrier:=Fin.cases x param
  let b:Fin (D.card+1)→T.carrier:=Fin.cases y param
  have move (i:Fin (D.card+1)):g.val (a i).val=(b i).val := by
    induction i using Fin.cases with
    | zero => exact xy
    | succ i => exact fg _ (mem_map_of_mem e (address.symm i).property)
  obtain ⟨h,hm⟩:=T.local_move a b ⟨g,move⟩
  refine ⟨h,?_,hm 0⟩
  intro z hz
  let d:D:=⟨z,hz⟩
  have E:=hm (address d).succ
  change h.val (address.symm (address d)).val=(address.symm (address d)).val at E
  simpa only [address.symm_apply_apply] using E

#print axioms one_generic_on_trace
end KiwiLean.R418.StronglyMinimalAction
