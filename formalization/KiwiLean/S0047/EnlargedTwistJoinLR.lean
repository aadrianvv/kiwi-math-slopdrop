import KiwiLean.S0047.EnlargedColumnPacketQuotient
import KiwiLean.S0047.EnlargedTwistJoinMass
import KiwiLean.S0047.EnlargedTwistJoinWitness
/-! Genuine three-factor LR induction with actual raw (possibly leaking)
local maps and separated witnessing coordinates. The two fixed prefix
masses are enough to force nonzero global induction. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation ColumnLR Equiv Equiv.Perm Representation
open scoped TensorProduct
variable {t m b d:ℕ}

private theorem joinedThree_equiv {X Y Z:Type*}
    [AddCommGroup X][Module ℂ X][AddCommGroup Y][Module ℂ Y][AddCommGroup Z][Module ℂ Z]
    (ρ:Representation ℂ (Perm (Fin t)) X)(σ:Representation ℂ (Perm (Fin m)) Y)
    (τ:Representation ℂ (Perm (Fin b)) Z)
    (u:IntertwiningMap ρ (wordRep t d))(v:IntertwiningMap σ (wordRep m d))(w:IntertwiningMap τ (wordRep b d))
    (gt:Perm (Fin t))(gm:Perm (Fin m))(gb:Perm (Fin b))(z:(X⊗[ℂ]Y)⊗[ℂ]Z):
    joinedThree u.toLinearMap v.toLinearMap w.toLinearMap
      (TensorProduct.map (TensorProduct.map (ρ gt) (σ gm)) (τ gb) z)=
      wordRep _ _ (finSumPerm (finSumPerm gt gm) gb)
        (joinedThree u.toLinearMap v.toLinearMap w.toLinearMap z):=by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    unfold joinedThree
    rw [TensorProduct.map_tmul,joined_pure,joined_pure,joined_equivariant]
    change positionProduct (twistSplitEquiv (t+m) b) _ _ =
      wordRep _ _ (sumPerm (twistSplitEquiv (t+m) b) (sumPerm (twistSplitEquiv t m) gt gm) gb) _
    rw [positionProduct_equivariant]
    exact congrArg (positionProduct (twistSplitEquiv (t+m) b) _) (LinearMap.congr_fun (w.isIntertwining' gb) y)
  | add z y ih jh =>simp only [map_add,ih,jh]

theorem three_sector_quotient_lift (a:Nat.Partition t)(b':Nat.Partition m)(c:Nat.Partition b)
    (mid:Nat.Partition (t+m))(out:Nat.Partition ((t+m)+b))
    (F:IntertwiningMap (sourceBlock mid) (packetProduct a b'))(surjF:Function.Surjective F)
    (G:IntertwiningMap (sourceBlock out) (packetProduct mid c))(surjG:Function.Surjective G)
    (u:IntertwiningMap (spechtRep (partitionTableau a)) (wordRep t d))
    (v:IntertwiningMap (spechtRep (partitionTableau b')) (wordRep m d))
    (w:IntertwiningMap (spechtRep (partitionTableau c)) (wordRep b d))
    (W:Fin d→ℕ)(T₁ T₂ s q:ℕ)(ord:T₁≤T₂)
    (um:∀x z,u x z≠0→(∑i,W (z i))=s)(vm:∀y z,v y z≠0→(∑i,W (z i))=q)
    (x₀:Specht (partitionTableau a))(y₀:Specht (partitionTableau b'))(z₀:Specht (partitionTableau c))
    (u₀:Fin t→Fin d)(v₀:Fin m→Fin d)(w₀:Fin b→Fin d)
    (nu:u x₀ u₀≠0)(nv:v y₀ v₀≠0)(nw:w z₀ w₀≠0)
    (uLo:∀i,W (u₀ i)<T₁)(vLo:∀i,W (v₀ i)<T₂)(vHi:∀i,T₁≤W (v₀ i))(wHi:∀i,T₂≤W (w₀ i))
    (S:Subrepresentation (wordRep ((t+m)+b) d))
    (pure:∀x y z,threeWord (u x) (v y) (w z)∈S):
    ∃A:IntertwiningMap (spechtRep (partitionTableau out)) S.toRepresentation,A≠0:=by
  let L:=joinedThree u.toLinearMap v.toLinearMap w.toLinearMap
  let Q:=TensorProduct.map F.toLinearMap (LinearMap.id : Specht (partitionTableau c) →ₗ[ℂ] Specht (partitionTableau c))
  let f:=L.comp (Q.comp G.toLinearMap)
  obtain ⟨xy,xy_eq⟩:=surjF (x₀⊗ₜ[ℂ]y₀)
  obtain ⟨p,p_eq⟩:=surjG (xy⊗ₜ[ℂ]z₀)
  let z:=witnessThree u₀ v₀ w₀
  have nz:f p z≠0:=by
    change L (TensorProduct.map F.toLinearMap LinearMap.id (G p)) z≠0
    rw [p_eq,TensorProduct.map_tmul,LinearMap.id_apply,IntertwiningMap.coe_toLinearMap,xy_eq]
    change joined (twistSplitEquiv (t+m) b) (joined (twistSplitEquiv t m) u.toLinearMap v.toLinearMap) w.toLinearMap
      ((x₀⊗ₜ[ℂ]y₀)⊗ₜ[ℂ]z₀) z≠0
    rw [joined_pure,joined_pure]
    change positionProduct _ (positionProduct _ (u x₀) (v y₀)) (w z₀) z≠0
    simp only [z,witnessThree,positionProduct,leftWord_join,rightWord_join]
    exact mul_ne_zero (mul_ne_zero nu nv) nw
  obtain ⟨lo,hi⟩:=witness_three_cuts u₀ v₀ w₀ W T₁ T₂ ord uLo vLo vHi wHi
  apply raw_multi_into_subrep (spechtRep (partitionTableau out)) S (threeCuts t m b) W
      (fun i=>if i then T₂ else T₁) (fun i=>if i then s+q else s) f _ _ _ p z nz lo hi
  · intro g hg x
    obtain ⟨gt,gm,gb,rfl⟩:=three_cut_factors g hg
    have H:=LinearMap.congr_fun (G.isIntertwining' (finSumPerm gt gm,gb)) x
    change G (spechtRep (partitionTableau out) (finSumPerm (finSumPerm gt gm) gb) x)=
      TensorProduct.map (spechtRep (partitionTableau mid) (finSumPerm gt gm)) (spechtRep (partitionTableau c) gb) (G x) at H
    change L (Q (G (spechtRep (partitionTableau out) (finSumPerm (finSumPerm gt gm) gb) x)))=_
    rw [H]
    have K (z:Specht (partitionTableau mid)⊗[ℂ]Specht (partitionTableau c)):
      Q (TensorProduct.map (spechtRep (partitionTableau mid) (finSumPerm gt gm))
        (spechtRep (partitionTableau c) gb) z)=
      TensorProduct.map (TensorProduct.map (spechtRep (partitionTableau a) gt) (spechtRep (partitionTableau b') gm))
        (spechtRep (partitionTableau c) gb) (Q z):=by
      induction z using TensorProduct.inductionOn with
      | tmul x y=>
        simp only [Q,TensorProduct.map_tmul,LinearMap.id_apply,IntertwiningMap.coe_toLinearMap]
        exact congrArg (fun V=>V⊗ₜ[ℂ]spechtRep (partitionTableau c) gb y) (LinearMap.congr_fun (F.isIntertwining' (gt,gm)) x)
      | add x y ih jh=>simp only [map_add,ih,jh]
    rw [K]
    exact joinedThree_equiv _ _ _ u v w gt gm gb (Q (G x))
  · intro i x v' h
    exact three_cut_mass u.toLinearMap v.toLinearMap w.toLinearMap W s q um vm (Q (G x)) v' h i
  · intro x
    have P (z:(Specht (partitionTableau a)⊗[ℂ]Specht (partitionTableau b'))⊗[ℂ]Specht (partitionTableau c)):
        L z∈S:=by
      induction z using TensorProduct.inductionOn with
      | tmul x y=>
        induction x using TensorProduct.inductionOn with
        | tmul p q=>
          change joinedThree u.toLinearMap v.toLinearMap w.toLinearMap ((p⊗ₜ[ℂ]q)⊗ₜ[ℂ]y)∈S
          unfold joinedThree
          rw [joined_pure,joined_pure]
          exact pure p q y
        | add x y ih jh=>rw [TensorProduct.add_tmul,map_add];exact S.toSubmodule.add_mem ih jh
      | add x y ih jh=>rw [map_add];exact S.toSubmodule.add_mem ih jh
    exact P (Q (G x))

#print axioms three_sector_quotient_lift
end
end KiwiLean.S0047.IntervalPacket
