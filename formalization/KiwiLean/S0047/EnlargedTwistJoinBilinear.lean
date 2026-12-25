import KiwiLean.S0047.EnlargedTwistJoinThreeImage
import KiwiLean.S0047.EnlargedTwistJoinSwap
import KiwiLean.S0047.EnlargedTwistJoinLocal
/-! Genuine physical three-block lifted words lie in selectedRep whenever
the chosen bottom Specht has h rows and the top label has fewer than h.
The middle word is completely arbitrary in its physical square image. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation
open scoped TensorProduct
variable {t m b D k h:ℕ} {α β γ δ ε θTop θBot:YoungDiagram}

theorem three_raw_in_selected_image (atop:Tableau t β)(amid:Tableau m γ)
    (abot:Tableau b δ)(a:Tableau ((t+m)+b) α)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (ht:β.colLen 0≤D)(hm:γ.colLen 0≤D)(hb:δ.colLen 0≤D)(he:ε.colLen 0≤D)(ha:α.colLen 0≤D)
    (botBound:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)(topLen:k=β.transpose.rowLens.length)
    (top:Tableau t θTop)(bot:Tableau b θBot)(height:h≤θBot.colLen 0)(small:θTop.colLen 0<h)
    (u:IntertwiningMap (spechtRep top) (wordRep t (D*D)))
    (v:IntertwiningMap (spechtRep bot) (wordRep b (D*D)))
    (umem:∀x,u x∈(physicalRaw atop ht).range)(vmem:∀x,v x∈(physicalRaw abot hb).range)
    (w:WordSpace m (D*D))(wmem:w∈(physicalRaw amid hm).range)
    (x:Specht top)(y:Specht bot):
    threeWord (u x) w (v y)∈Submodule.map (physicalRaw a ha).toLinearMap
      (selectedSpan a k h) :=by
  classical
  let R:=physicalRaw a ha
  have raw (y:Specht bot)(x:Specht top) : threeWord (u x) w (v y)∈
      Submodule.map R.toLinearMap (packetSpace a k (Set.range (bottomLabels t m b)) (Set.range (topLabels t m b))) :=
    three_raw_in_packet_image atop amid abot a mid all ht hm hb he ha botBound topLen _ _ _ (umem x) wmem (vmem y)
  let Z (y:Specht bot)(x:Specht top):Sq a:=Classical.choose (Submodule.mem_map.mp (raw y x))
  have pack (y:Specht bot)(x:Specht top):Z y x∈packetSpace a k (Set.range (bottomLabels t m b)) (Set.range (topLabels t m b)):=
    (Classical.choose_spec (Submodule.mem_map.mp (raw y x))).1
  have repr (y:Specht bot)(x:Specht top): R (Z y x)=threeWord (u x) w (v y):=
    (Classical.choose_spec (Submodule.mem_map.mp (raw y x))).2
  have inj:Function.Injective R:=physicalRaw_injective a ha
  let F:Specht bot→ₗ[ℂ](Specht top→ₗ[ℂ] Sq a):={
    toFun:=fun j=>{
      toFun:=Z j
      map_add':=by
        intro s q
        apply inj
        simp only [map_add,repr]
        ext W
        simp [threeWord,positionProduct,add_mul]
      map_smul':=by
        intro c s
        apply inj
        simp only [map_smul,repr,RingHom.id_apply]
        ext W
        simp [threeWord,positionProduct,mul_assoc,mul_left_comm,mul_comm] }
    map_add':=by
      intro j l
      apply LinearMap.ext
      intro s
      change Z (j+l) s=Z j s+Z l s
      apply inj
      simp only [map_add,repr]
      ext W
      simp [threeWord,positionProduct,mul_add]
    map_smul':=by
      intro c j
      apply LinearMap.ext
      intro s
      change Z (c • j) s=c • Z j s
      apply inj
      simp only [map_smul,repr]
      ext W
      simp [threeWord,positionProduct,mul_assoc,mul_left_comm,mul_comm] }
  have be (i j:Fin b)(_ne:i≠j)(s:Specht bot)(q:Specht top):
      sqRep a (Equiv.swap (bottomLabels t m b i) (bottomLabels t m b j)) (F s q)=
        F (spechtRep bot (Equiv.swap i j) s) q:=by
    apply inj
    change R (sqRep a _ (Z s q))=R (Z _ q)
    rw [show R (sqRep a _ (Z s q))=wordRep _ _ _ (R (Z s q)) from LinearMap.congr_fun (R.isIntertwining' _) _,
      repr,repr,threeWord_bottom_swap]
    rw [show v (spechtRep bot (Equiv.swap i j) s)=wordRep _ _ _ (v s) from LinearMap.congr_fun (v.isIntertwining' _) _]
  have te (i j:Fin t)(_ne:i≠j)(s:Specht bot)(q:Specht top):
      sqRep a (Equiv.swap (topLabels t m b i) (topLabels t m b j)) (F s q)=
        F s (spechtRep top (Equiv.swap i j) q):=by
    apply inj
    change R (sqRep a _ (Z s q))=R (Z s _)
    rw [show R (sqRep a _ (Z s q))=wordRep _ _ _ (R (Z s q)) from LinearMap.congr_fun (R.isIntertwining' _) _,
      repr,repr,threeWord_top_swap]
    rw [show u (spechtRep top (Equiv.swap i j) q)=wordRep _ _ _ (u q) from LinearMap.congr_fun (u.isIntertwining' _) _]
  have H:=local_bilinear_selected a bot top (bottomLabels t m b) (topLabels t m b)
    height small F pack be te y x
  exact ⟨Z y x,H,repr y x⟩

#print axioms three_raw_in_selected_image
end
end KiwiLean.S0047.Allocation
