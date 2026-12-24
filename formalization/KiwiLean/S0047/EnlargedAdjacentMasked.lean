import KiwiLean.S0047.EnlargedProjectedSplit
import KiwiLean.S0047.EnlargedAdjPortNeighbor
/-! Genuine single-band occurrences for a pair of adjacent columns, after
embedding its alphabet in *any* common ambient alphabet. The ordinary band
theorem is the credited OpenAI port. Here its square is split into its true
exchange sectors, without choosing a sign in advance. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation Equiv
open scoped TensorProduct

lemma mask_lift_single {n d D:ℕ} (f:Fin d→Fin D) (H:Fin D→Prop) (w:Fin n→Fin d):
    wordMask H (letterLift f (Pi.single w 1))=letterLift f (wordMask (H ∘ f) (Pi.single w 1)):=by
  classical
  rw [letterLift_single]
  change coordinateProjection _ (Pi.single (f ∘ w) 1) = letterLift f (coordinateProjection _ (Pi.single w 1))
  rw [coordinateProjection_single,coordinateProjection_single]
  by_cases ok:∀i,H ((f ∘ w) i)
  · rw [ite_eq_left ok,ite_eq_left (show ∀i,(H ∘ f) (w i) from ok),letterLift_single]
  · rw [ite_eq_right ok,ite_eq_right (show ¬∀i,(H ∘ f) (w i) from ok),map_zero]

theorem mask_lift {n d D:ℕ} (f:Fin d→Fin D) (H:Fin D→Prop) (x:WordSpace n d):
    wordMask H (letterLift f x)=letterLift f (wordMask (H ∘ f) x):=by
  have E:x=∑w,x w • (Pi.single w 1:WordSpace n d):=by funext w;simp [Pi.single_apply]
  conv_lhs=>rw [E]
  conv_rhs=>rw [E]
  simp only [map_sum,map_smul,mask_lift_single]

def mappedRange {n d D:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] {ρ:Representation ℂ (Perm (Fin n)) V}
    (P:IntertwiningMap ρ (wordRep n d)) (Q:IntertwiningMap ρ (wordRep n D))
    (F:IntertwiningMap (wordRep n d) (wordRep n D)) (sq:∀x,Q x=F (P x)):
    IntertwiningMap P.range.toRepresentation Q.range.toRepresentation where
  toLinearMap := (F.toLinearMap.comp P.range.toSubmodule.subtype).codRestrict Q.range.toSubmodule (by
    rintro ⟨_,x,rfl⟩;exact ⟨x,sq x⟩)
  isIntertwining' g:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun (F.isIntertwining' g) x.val

theorem output_projected_some_sign {n D:ℕ} {α μ:YoungDiagram} (a:Tableau n α)
    (t:Tableau n μ) (h:α.colLen 0≤D) (I:Set ℕ)
    (ordinary:∃J:IntertwiningMap (spechtRep t)
      (projectedSpechtTensor a a (Balance.inOutputs I) (Balance.inOutputs_invariant I)).toRepresentation,
      Function.Injective J):
    ∃p:Bool,CompressedOccurrence a t p (maskAlphabet h (fun i=>Balance.output i∈I)):=by
  classical
  let H:Fin (D*D)→Prop:=fun i=>Balance.output i∈I
  let f:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  let H₀:Fin (α.colLen 0*α.colLen 0)→Prop:=fun i=>Balance.output i∈I
  have same:H ∘ f=H₀:=by
    funext i;simp only [H,H₀,f,Balance.output,pairLetterMap,Function.comp_apply,Equiv.symm_apply_apply,Fin.val_castLE]
  obtain ⟨J,inj⟩:=ordinary
  let J':IntertwiningMap (spechtRep t) ((wordMask H₀).comp (spechtTensorMap a a)).range.toRepresentation:=J
  have nj:J'≠0:=by
    intro z
    let v:Specht t:=⟨polytabloid t,mem_cyclic _ _⟩
    have he:J v=J 0:=(DFunLike.congr_fun z v).trans (map_zero J).symm
    exact polytabloid_ne_zero t (congrArg Subtype.val (inj he))
  obtain ⟨p,g,ng⟩:=projected_some_sign a t (wordMask H₀) J' nj
  let P:=compressedMap a p (wordMask H₀)
  let Q:=compressedMap a p (maskAlphabet h H)
  let F:=letterLift (n:=n) f
  have sq:∀x:(signedSquare (spechtRep a) p).toSubmodule,Q x=F (P x):=by
    intro x;change wordMask H (letterLift f (spechtTensorMap a a x.val))=letterLift f (wordMask H₀ _)
    rw [mask_lift,same]
    rfl
  let R : IntertwiningMap P.range.toRepresentation Q.range.toRepresentation := {
    toLinearMap := (F.toLinearMap.comp P.range.toSubmodule.subtype).codRestrict Q.range.toSubmodule (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,sq x⟩)
    isIntertwining' s := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun (F.isIntertwining' s) x.val }
  have hR:Function.Injective R:=by
    intro x y he;apply Subtype.ext
    apply letterLift_injective f (pairLetterMap_injective _ _ (Fin.castLE_injective _) (Fin.castLE_injective _))
    exact congrArg Subtype.val he
  exact ⟨p,R.comp g,intertwining_comp_ne_zero R hR g ng⟩


theorem adjacent_projected {r D:ℕ} (hr:2≤r)
    (a:Tableau (2*r+1) (ShortColumns.shape r 1).transpose)
    {μ:YoungDiagram} (t:Tableau (2*r+1) μ) (hμ:μ.colLen 0≤4)
    (h:(ShortColumns.shape r 1).transpose.colLen 0≤D):
    ∃p:Bool,CompressedOccurrence a t p (maskAlphabet h (fun i=>Balance.output i∈Set.Icc r (r+1))) :=by
  exact output_projected_some_sign a t h _ (Balance.neighboring_large r hr a a μ t hμ)

#print axioms adjacent_projected
end
end KiwiLean.S0047.IntervalPacket

