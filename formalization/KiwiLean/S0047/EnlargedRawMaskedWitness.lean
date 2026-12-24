import KiwiLean.S0047.EnlargedPacketPhysicalMass
import KiwiLean.S0047.EnlargedPacketImage
import KiwiLean.S0047.ProjectedPacketRealization
import OAI.RepresentationTheory.Saxl.BandSupport
/-! An actual mask constituent lifts to a raw Specht map and a *single*
admissible nonzero coordinate. Every coordinate of every vector in its raw
image has the correct uncompressed pair mass. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation Equiv
open scoped TensorProduct

lemma lifted_word_preimage {n d D:ℕ} (f:Fin d→Fin D) (hf:Function.Injective f)
    (x:WordSpace n d) (w:Fin n→Fin D) (nz:letterLift f x w≠0):
    ∃v:Fin n→Fin d,w=f ∘ v ∧ x v≠0:=by
  classical
  have Q:=letterLift_mem_alphabet (Set.range f) f (fun i=>⟨i,rfl⟩) x
  have all:= (alphabetSub_iff (Set.range f) _).mp Q w nz
  choose v hv using all
  have eq:w=f ∘ v:=funext (fun i=>(hv i).symm)
  exact ⟨v,eq,by simpa only [eq,letterLift_eval f hf] using nz⟩

theorem raw_mass {n D:ℕ} {a:YoungDiagram} (t:Tableau n a) (h:a.colLen 0≤D)
    (u v:Fin D→ℕ) (p:Bool) {Z:WordSpace n (D*D)}
    (z:Z∈(compressedMap t p (letterLift (pairLetterMap (Fin.castLE h) (Fin.castLE h)))).range)
    (w:Fin n→Fin (D*D)) (nz:Z w≠0):
    (∑i,pairWeight u v (w i))=rowMass t (u ∘ Fin.castLE h)+rowMass t (v ∘ Fin.castLE h):=by
  obtain ⟨x,rfl⟩:=z
  let f:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  have ex:letterLift f (spechtTensorMap t t x.val) w≠0:=nz
  obtain ⟨w',eq,nonzero⟩:=lifted_word_preimage f (pairLetterMap_injective _ _ (Fin.castLE_injective h) (Fin.castLE_injective h)) _ w ex
  rw [eq]
  have same (j:Fin (a.colLen 0*a.colLen 0)):
      pairWeight u v (f j)=pairWeight (u ∘ Fin.castLE h) (v ∘ Fin.castLE h) j:=by simp [pairWeight,f,pairLetterMap]
  simpa only [Function.comp_apply,same] using physical_mass t t (u ∘ Fin.castLE h) (v ∘ Fin.castLE h) x.val w' nonzero

theorem raw_masked_witness {n D:ℕ} {a b:YoungDiagram} (t:Tableau n a) (v:Tableau n b) (p:Bool)
    (h:a.colLen 0≤D) (H:Fin (D*D)→Prop)
    (hit:CompressedOccurrence t v p (maskAlphabet h H)):
    ∃f:IntertwiningMap (spechtRep v) (wordRep n (D*D)),
      (∀x,f x∈(compressedMap t p (letterLift (pairLetterMap (Fin.castLE h) (Fin.castLE h)))).range) ∧
      ∃x w,f x w≠0 ∧ ∀i,H (w i):=by
  classical
  obtain ⟨g,ng⟩:=hit
  let P:=compressedMap t p (maskAlphabet h H)
  let R:IntertwiningMap (signedSquare (spechtRep t) p).toRepresentation P.range.toRepresentation:={
    toLinearMap:=P.toLinearMap.rangeRestrict
    isIntertwining' s:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun (P.isIntertwining' s) x }
  have sur :Function.Surjective R:=P.toLinearMap.surjective_rangeRestrict
  obtain ⟨i,right⟩:=KiwiLean.S0047.Allocation.finite_equivariant_section R sur
  let A:=compressedMap t p (letterLift (pairLetterMap (Fin.castLE h) (Fin.castLE h)))
  let f:=A.comp (i.comp g)
  refine ⟨f,fun x=>⟨i (g x),rfl⟩,?_⟩
  have detect:∃x w,(g x).val w≠0:=by
    by_contra! hh
    apply ng;apply IntertwiningMap.ext;apply LinearMap.ext;intro x;apply Subtype.ext;funext w;exact hh x w
  obtain ⟨x,w,nz⟩:=detect
  have eq:wordMask H (f x)=(g x).val:=congrArg Subtype.val (right (g x))
  have ev:=congrFun eq w
  change coordinateProjection (fun w:Fin n→Fin (D*D)=>∀i,H (w i)) (f x) w=(g x).val w at ev
  rw [coordinateProjection_apply] at ev
  by_cases ok:∀i,H (w i)
  · rw [ite_eq_left ok] at ev;exact ⟨x,w,ev.symm ▸ nz,ok⟩
  · rw [ite_eq_right ok] at ev;exact False.elim (nz ev.symm)
#print axioms raw_masked_witness
#print axioms raw_mass
end
end KiwiLean.S0047.IntervalPacket
