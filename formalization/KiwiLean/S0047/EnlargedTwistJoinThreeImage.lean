import KiwiLean.S0047.EnlargedTwistJoinThreeAtoms
/-! Full arbitrary local physical Specht-square images (including
ordinary, unsplit factors) lift into the allocated global packet space. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation
open scoped TensorProduct
variable {t m b D k:ℕ} {α β γ δ ε:YoungDiagram}

private def productFixLeft {l r d:ℕ}(x:WordSpace l d):WordSpace r d→ₗ[ℂ]WordSpace (l+r) d:=
  (positionTensor finSumFinEquiv.symm).toLinearMap.comp (TensorProduct.mk ℂ _ _ x)
private def productFixRight {l r d:ℕ}(y:WordSpace r d):WordSpace l d→ₗ[ℂ]WordSpace (l+r) d:=
  (positionTensor finSumFinEquiv.symm).toLinearMap.comp ((TensorProduct.mk ℂ _ _).flip y)
private lemma fixleft_apply {l r d:ℕ}(x:WordSpace l d)(y:WordSpace r d):
    productFixLeft x y=positionProduct finSumFinEquiv.symm x y:=
  positionTensor_tmul _ _ _
private lemma fixright_apply {l r d:ℕ}(x:WordSpace l d)(y:WordSpace r d):
    productFixRight y x=positionProduct finSumFinEquiv.symm x y:=
  positionTensor_tmul _ _ _

theorem three_raw_in_packet_image (atop:Tableau t β)(amid:Tableau m γ)
    (abot:Tableau b δ)(a:Tableau ((t+m)+b) α)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (ht:β.colLen 0≤D)(hm:γ.colLen 0≤D)(hb:δ.colLen 0≤D)(he:ε.colLen 0≤D)(ha:α.colLen 0≤D)
    (botBound:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)(topLen:k=β.transpose.rowLens.length)
    (x:WordSpace t (D*D))(y:WordSpace m (D*D))(z:WordSpace b (D*D))
    (hx:x∈(physicalRaw atop ht).range)(hy:y∈(physicalRaw amid hm).range)(hz:z∈(physicalRaw abot hb).range):
    threeWord x y z∈Submodule.map (physicalRaw a ha).toLinearMap
        (packetSpace a k (Set.range (bottomLabels t m b)) (Set.range (topLabels t m b))) :=by
  let U:=Submodule.map (physicalRaw a ha).toLinearMap
        (packetSpace a k (Set.range (bottomLabels t m b)) (Set.range (topLabels t m b)))
  let F : WordSpace t (D*D)→ₗ[ℂ]WordSpace ((t+m)+b) (D*D):=
    (productFixRight z).comp (productFixRight y)
  have Fe:(F x)=threeWord x y z:=by simp only [F,LinearMap.comp_apply,fixright_apply,threeWord]
  rw [←Fe]
  apply physical_raw_induction atop ht F U _ hx
  intro s s'
  let X:=physicalRaw atop ht (atom atop s s')
  let G:WordSpace m (D*D)→ₗ[ℂ]WordSpace ((t+m)+b) (D*D):=
    (productFixRight z).comp (productFixLeft X)
  have Gf:F X=G y:=by simp only [F,G,LinearMap.comp_apply,fixright_apply,fixleft_apply]
  rw [show F (physicalRaw atop ht (atom atop s s'))=G y from Gf]
  apply physical_raw_induction amid hm G U _ hy
  intro v v'
  let Y:=physicalRaw amid hm (atom amid v v')
  let H:WordSpace b (D*D)→ₗ[ℂ]WordSpace ((t+m)+b) (D*D):=
    productFixLeft (positionProduct finSumFinEquiv.symm X Y)
  have Hg:G Y=H z:=by simp only [G,H,LinearMap.comp_apply,fixright_apply,fixleft_apply]
  rw [show G (physicalRaw amid hm (atom amid v v'))=H z from Hg]
  apply physical_raw_induction abot hb H U _ hz
  intro w w'
  change H (physicalRaw abot hb (atom abot w w'))∈U
  simp only [H,fixleft_apply]
  change threeWord X Y (physicalRaw abot hb (atom abot w w'))∈U
  exact three_atoms_in_packet_image atop s s' amid v v' abot w w' a mid all ht hm hb he ha botBound topLen

#print axioms three_raw_in_packet_image
end
end KiwiLean.S0047.Allocation
