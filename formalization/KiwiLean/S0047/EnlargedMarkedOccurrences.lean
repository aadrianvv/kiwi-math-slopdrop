import KiwiLean.S0047.EnlargedMarkedAlphabet
import KiwiLean.S0047.EnlargedColumnSector
/-! Place the ordinary band in a *particular* physical sign and the actual
smaller staircase in either desired sign. No unconditional split property
of the band and no recovery of a cyclic occurrence from an ambient one. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare Cut Representation
open scoped TensorProduct

def alignMap {n a d:ℕ} (h:a=d):IntertwiningMap (wordRep n (a*d)) (wordRep n (d*d)):=by
  subst a;exact IntertwiningMap.id _
lemma alignMap_eq {n a d:ℕ} (h:a=d) (x:WordSpace n (a*d)):alignMap h x=align h x:=by subst a;rfl
lemma alignMap_inj {n a d:ℕ} (h:a=d):Function.Injective (alignMap (n:=n) h):=by subst a;exact fun _ _ e=>e

lemma signed_high_map {M b δ:ℕ} (hm:4≤M) {ν:YoungDiagram} (t:Tableau (staircase (M-2)).card ν)
    (p:Bool) (hp:HasSignedCyclic t p):
    ∃ K:IntertwiningMap (spechtRep t) (wordRep (staircase (M-2)).card ((candidate M b δ).colLen 0*(candidate M b δ).colLen 0)),
      K≠0 ∧ ∀x,K x∈cyclic (wordRep _ _) (align (eqHeight M b δ) (candidateHighWord M b δ hm)) ∧
          KiwiLean.S0047.pairFlip _ _ (K x)=flipSign ℂ p • K x:=by
  obtain ⟨f,nf⟩:=hp
  let I:=subrepInclusion (signedCyclic (M-2) p)
  let A:=pairLift (n:=(staircase (M-2)).card) (candidateHighLetter M b δ hm)
  refine ⟨A.comp (I.comp f),intertwining_comp_ne_zero A (pairLift_injective _ (candidateHighLetter_injective M b δ hm)) _
    (intertwining_comp_ne_zero I (fun _ _ h=>Subtype.ext h) f nf),?_⟩
  intro x
  change A (f x).val∈_ ∧ KiwiLean.S0047.pairFlip _ _ (A (f x).val)=flipSign ℂ p • A (f x).val
  constructor
  · rw [physical_high];exact intertwiner_cyclic_mem A _ _ (f x).property.1
  · have H:=Module.End.mem_eigenspace_iff.mp (f x).property.2
    change KiwiLean.S0047.pairFlip _ _ (f x).val=flipSign ℂ p • (f x).val at H
    exact (flip_lift _ _).trans ((congrArg A H).trans (map_smul A _ _))

lemma signed_band_map {n a d:ℕ} (h:a=d) {η:YoungDiagram} (s:Tableau n η) (u:WordSpace n (a*d))
    (f:IntertwiningMap (spechtRep s) (cyclic (wordRep _ _) u).toRepresentation) (nf:f≠0):
    ∃q:Bool,∃G:IntertwiningMap (spechtRep s) (wordRep n (d*d)),
      G≠0 ∧ ∀x,G x∈cyclic (wordRep _ _) (sectorProj _ _ q (align h u)):=by
  classical
  let I:=subrepInclusion (cyclic (wordRep _ _) u)
  let G:=(alignMap h).comp (I.comp f)
  have nz:G≠0:=intertwining_comp_ne_zero _ (alignMap_inj h) _
    (intertwining_comp_ne_zero I (fun _ _ e=>Subtype.ext e) f nf)
  obtain ⟨x,hx⟩:∃x,G x≠0:=by
    by_contra! H;apply nz;apply IntertwiningMap.ext;apply LinearMap.ext;exact H
  obtain ⟨q,hq⟩:=some_sector (G x) hx
  refine ⟨q,(sectorProj _ _ q).comp G,fun e=>hq (DFunLike.congr_fun e x),?_⟩
  intro y
  apply intertwiner_cyclic_mem (sectorProj _ _ q)
  rw [←alignMap_eq]
  exact intertwiner_cyclic_mem (alignMap h) u (f y).val (f y).property

#print axioms signed_high_map
#print axioms signed_band_map
end
end KiwiLean.S0047.Marked
