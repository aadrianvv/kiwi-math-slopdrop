import KiwiLean.S0047.EnlargedGapPortWords
import KiwiLean.S0047.EnlargedGapPortTwoPaths
/-! Scoped Lean 4.35 port of Band/TwoPathGeometry from OpenAI's Universal Tensor Squares.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Global imports are replaced with the exact dependencies of these declarations. -/
namespace OAI.Saxl.Balance
noncomputable section
open scoped TensorProduct

theorem two_paths (q : ℕ)
    (a b : Tableau (2*q+2) (ShortColumns.shape q 2).transpose)
    (μ : YoungDiagram) (t : Tableau (2*q+2) μ) (hμ : μ.colLen 0 ≤ 4)
    (ho : ∃ j, μ.colLen j % 2 = 1) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (projectedSpechtTensor a b (inOutputs (Set.Icc q (2*q+3)))
        (inOutputs_invariant (Set.Icc q (2*q+3)))).toRepresentation,
      Function.Injective F := by
  have hn : μ.card = 2*q+2 := by
    have h := Fintype.card_congr t
    simpa only [Fintype.card_fin, Fintype.card_coe] using h.symm
  obtain ⟨p,rs,hpq,hp,hrs,hr,hc⟩ := Columns.odd_column_split q μ hn hμ ho
  let r := q-p
  have hrq : p+r=q := by omega
  have heq : 2*q+2 = (2*p+1)+(2*r+1) := by omega
  let e : Fin (2*q+2) ≃ Fin (2*p+1) ⊕ Fin (2*r+1) :=
    (finCongr heq).trans finSumFinEquiv.symm
  let s := transposeTableau (twoPathLeft p r q hrq e)
  let u := transposeTableau (twoPathRight p r q hrq e)
  let D := pairWordMap (n := 2*q+2)
    (letterLift (twoPathLetter q)) (letterLift (twoPathLetter q))
  let v := wordTensor _ _ _
    (polytabloid (transposeTableau s) ⊗ₜ[ℂ] polytabloid (transposeTableau u))
  have hs : ∃ f : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*q+2) 4) (D v)).toRepresentation, f ≠ 0 := by
    dsimp only [D, v, s, u]
    rw [twoPath_pair_word, cyclic_smul_eq _ _ _ (pow_ne_zero q (by norm_num))]
    exact Columns.two_path_cyclic_support_placed p r rs hp hrs hr μ hc t e
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg⟩ := cyclic_projection_support D v f hf
  exact projectedTensor_support_of_coordinate a s b u t _ _
    (twoPath_outputs p r q hrq e) g hg


#print axioms two_paths

end
end OAI.Saxl.Balance

