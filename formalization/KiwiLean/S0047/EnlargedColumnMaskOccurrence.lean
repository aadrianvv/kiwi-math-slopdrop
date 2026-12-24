import KiwiLean.S0047.EnlargedColumnSumMask
import KiwiLean.S0047.ColumnPacketFrequency

/-! A true *symmetric* constituent in the compressed square supplied by
column-content dominance. This also supplies the exceptional k=2 two-row
arm, for which the whole pair alphabet certainly does not survive. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl KiwiLean.S0047.Shape
open scoped TensorProduct

theorem column_mask_content {n D k:ℕ} {α μ:YoungDiagram} (a:Tableau n α) (t:Tableau n μ)
    (h:α.colLen 0≤D) (height:α.colLen 0≤k) (θ:YoungDiagram) (hc:μ.card=θ.card)
    (hd:Dominates μ θ) (f:Fin (α.colLen 0)→Fin (θ.colLen 0))
    (hw:∀j,(Finset.univ.filter (fun i=>f (columnLengthWord a i)=j)).card=θ.rowLen j) :
    CompressedOccurrence a t true (maskAlphabet h (bottomLetters k D)) :=by
  let M:=compressedMap a true (maskAlphabet h (bottomLetters k D))
  let w:=f ∘ columnLengthWord a
  obtain ⟨F,hF⟩:=young_orbit_map θ μ t hc hd w (Equiv.refl _) hw
  let P:Representation.IntertwiningMap M.range.toRepresentation (wordRep n (θ.colLen 0)):=
    (letterLift f).comp ((orbitProjection (columnLengthWord a)).comp
      ((pairSumMap n D (α.colLen 0)).comp (subrepInclusion M.range)))
  let Q:=F.comp P
  let v:Specht a:=⟨polytabloid a,mem_cyclic _ _⟩
  let z:(signedSquare (spechtRep a) true).toSubmodule:=⟨v ⊗ₜ[ℂ] v,by
    apply Module.End.mem_eigenspace_iff.mpr;change TensorProduct.comm ℂ _ _ (v ⊗ₜ[ℂ] v)=flipSign ℂ true • _;simp [flipSign]⟩
  let m:M.range.toSubmodule:=⟨M z,⟨z,rfl⟩⟩
  have hp:P m=((Nat.card (columnGroup a):ℂ)*signC (columnReversal a).val) • Pi.single w 1:=by
    change letterLift f (orbitProjection _ (pairSumMap n D _ (maskAlphabet h (bottomLetters k D) (spechtTensorMap a a (v ⊗ₜ[ℂ] v)))))=_
    rw [masked_pair_sum h height]
    have e:spechtTensorMap a a (v ⊗ₜ[ℂ] v)=wordTensor _ _ _ (polytabloid a ⊗ₜ[ℂ] polytabloid a):=by unfold spechtTensorMap;rfl
    rw [e,squared_polytabloid_projection,map_smul,letterLift_single]
  apply specht_map_back_of_nonzero M.range.toRepresentation t Q
  intro zero
  have H:=DFunLike.congr_fun zero m
  change F (P m)=0 at H
  rw [hp,map_smul] at H
  exact smul_ne_zero (column_projection_coefficient_ne_zero a) hF H

theorem column_mask_trivial {n D k:ℕ} {α:YoungDiagram} (hn:0<n) (a:Tableau n α)
    (t:Tableau n (rect 1 n)) (h:α.colLen 0≤D) (height:α.colLen 0≤k) :
    CompressedOccurrence a t true (maskAlphabet h (bottomLetters k D)):=by
  obtain ⟨θ,f,sz,wf⟩:=word_frequency_shape (columnLengthWord a) hn
  have sz':(rect 1 n).card=n:=by simp [rect_card]
  apply column_mask_content a t h height θ (sz'.trans sz.symm) _ f wf.1
  intro r;cases r with
  | zero=>simp [rowPrefix]
  | succ r=>
    rw [rowPrefix_eq_card (rect 1 n) (by rw [rect_col];split_ifs;omega),sz',←sz]
    exact rowPrefix_le_card _ _

#print axioms column_mask_content
#print axioms column_mask_trivial
end
end KiwiLean.S0047.Contraction
