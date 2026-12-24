import KiwiLean.S0047.SlonimSelectedEmbeddings
import KiwiLean.S0047.SubrangeTransport
/-! A nonzero literal flag test against a real selected atom of the transposed
target gives both signed copies of the original target in the true cyclic square. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl

theorem double_of_selected_contraction {m j : ℕ} {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (s : Tableau (staircase m).card μ.transpose)
    (L : Fin (μ.transpose.colLen 0)→Fin ((staircase m).colLen 0)→ℂ)
    (x : TSpace m) (hx : x∈selectedSpace m j) (hreal : star x.val=x.val)
    (hpair : dotProduct (wordMap L (polytabloid s)) x.val≠0) :
    ∀ p : Bool, HasSignedCyclic t p := by
  let rt := transposeTableau t
  let S := selectedRep m j
  let M := (subrepInclusion (tabloidOrbit m)).comp (subrepInclusion S)
  let C := cyclic (wordRep _ _) x.val
  have hC : C≤M.range := (cyclic_le _ _ _).mpr ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨f,hf⟩ := hom_to_cyclic_of_pair L (spechtSub rt) ⟨polytabloid s,polytabloid_mem_all rt s⟩ x.val hreal hpair
  obtain ⟨g,hg⟩ := subrange_support (tabloidOrbit m).toRepresentation (wordRep _ _) (spechtRep rt) S M C hC f hf
  obtain ⟨E⟩ := specht_sign_transpose t
  intro p
  let I := selectedEmbedding m j p
  refine ⟨I.comp ((signTwistMap g).comp E.toIntertwiningMap),?_⟩
  intro he; apply hg; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro z
  have h := congrArg (fun T : Representation.IntertwiningMap (spechtRep t) (signedCyclic m p).toRepresentation => T (E.symm z)) he
  change I (g (E (E.symm z)))=0 at h
  rw [E.apply_symm_apply] at h
  exact selectedEmbedding_injective m j p (h.trans (map_zero I).symm)

#print axioms double_of_selected_contraction
end
end KiwiLean.S0047.Slonim
