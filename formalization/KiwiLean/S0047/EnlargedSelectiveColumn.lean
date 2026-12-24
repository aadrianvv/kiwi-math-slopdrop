import KiwiLean.S0047.EnlargedSelectivePairSum
import KiwiLean.S0047.ColumnPacketFrequency
/-! A true symmetric constituent at the *exact single output* of a rectangle of equal columns, not merely the entire lower triangular band. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl KiwiLean.S0047.Shape
open scoped TensorProduct

theorem selective_mask_content {n D:ℕ} {α μ:YoungDiagram} (a:Tableau n α) (t:Tableau n μ)
    (h:α.colLen 0≤D) (I:Set ℕ) (cols:∀i,(columnLengthWord a i).val+1∈I) (θ:YoungDiagram) (hc:μ.card=θ.card)
    (hd:Dominates μ θ) (f:Fin (α.colLen 0)→Fin (θ.colLen 0))
    (hw:∀j,(Finset.univ.filter (fun i=>f (columnLengthWord a i)=j)).card=θ.rowLen j) :
    CompressedOccurrence a t true (maskAlphabet h (fun i=>Balance.output i∈I)) :=by
  let M:=compressedMap a true (maskAlphabet h (fun i=>Balance.output i∈I))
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
    change letterLift f (orbitProjection _ (pairSumMap n D _ (maskAlphabet h (fun i=>Balance.output i∈I) (spechtTensorMap a a (v ⊗ₜ[ℂ] v)))))=_
    rw [on_output_orbit h I _ _ cols]
    have e:spechtTensorMap a a (v ⊗ₜ[ℂ] v)=wordTensor _ _ _ (polytabloid a ⊗ₜ[ℂ] polytabloid a):=by unfold spechtTensorMap;rfl
    rw [e,squared_polytabloid_projection,map_smul,letterLift_single]
  apply specht_map_back_of_nonzero M.range.toRepresentation t Q
  intro zero
  have H:=DFunLike.congr_fun zero m
  change F (P m)=0 at H
  rw [hp,map_smul] at H
  exact smul_ne_zero (column_projection_coefficient_ne_zero a) hF H

theorem selective_mask_trivial {n D:ℕ} {α:YoungDiagram} (hn:0<n) (a:Tableau n α)
    (t:Tableau n (rect 1 n)) (h:α.colLen 0≤D) (I:Set ℕ) (cols:∀i,(columnLengthWord a i).val+1∈I) :
    CompressedOccurrence a t true (maskAlphabet h (fun i=>Balance.output i∈I)):=by
  obtain ⟨θ,f,sz,wf⟩:=word_frequency_shape (columnLengthWord a) hn
  have sz':(rect 1 n).card=n:=by simp [rect_card]
  apply selective_mask_content a t h I cols θ (sz'.trans sz.symm) _ f wf.1
  intro r;cases r with
  | zero=>simp [rowPrefix]
  | succ r=>
    rw [rowPrefix_eq_card (rect 1 n) (by rw [rect_col];split_ifs;omega),sz',←sz]
    exact rowPrefix_le_card _ _

theorem equal_columns_at_single_output {n D u b:ℕ} (hn:0<n)
    (a:Tableau n (rect u b)) (t:Tableau n (rect 1 n)) (h:(rect u b).colLen 0≤D):
    CompressedOccurrence a t true (maskAlphabet h (fun i=>Balance.output i∈({u}:Set ℕ))):=by
  apply selective_mask_trivial hn a t h
  intro i
  have mem:=YoungDiagram.mem_iff_lt_colLen.mp (a i).property
  have col:(a i).val.2<b:=by
    rw [rect_col] at mem
    split_ifs at mem <;>omega
  change ((rect u b).colLen (a i).val.2-1)+1=u
  rw [rect_col,ite_eq_left col] at mem ⊢
  omega
#print axioms equal_columns_at_single_output
end
end KiwiLean.S0047.Contraction

