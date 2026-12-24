import KiwiLean.S0047.EnlargedTwistJoinTableau
import KiwiLean.S0047.EnlargedTwistJoinRaw
/-! Genuine three-block polytabloid pairs for top, middle, bottom.
No formal packet quotient or target-transpose invariance is assumed. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {t m b D k:ℕ} {α β γ δ ε:YoungDiagram}
def topLabels (t m b:ℕ):Fin t↪Fin ((t+m)+b):=
  ⟨fun i=>Fin.castAdd b (Fin.castAdd m i),by intro i j e;exact Fin.ext (congrArg (fun z:Fin ((t+m)+b)=>z.val) e)⟩
def bottomLabels (t m b:ℕ):Fin b↪Fin ((t+m)+b):=
  ⟨Fin.natAdd (t+m),by intro i j e;apply Fin.ext;have E:=congrArg Fin.val e;change t+m+i.val=t+m+j.val at E;omega⟩

def joinThreeTableau (s:Tableau t β)(v:Tableau m γ)(w:Tableau b δ)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens):
    Tableau ((t+m)+b) α := joinedTableau (joinedTableau s v mid) w all

theorem joinThree_bottom (s:Tableau t β)(v:Tableau m γ)(w:Tableau b δ)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (hb:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)
    (i:Fin ((t+m)+b))(hi:i∈Set.range (bottomLabels t m b)):
    α.colLen ((joinThreeTableau s v w mid all) i).val.2≤k:=by
  obtain ⟨j,rfl⟩:=hi
  apply hb
  exact joined_col_right (joinedTableau s v mid) w all j

theorem joinThree_outside_top (s:Tableau t β)(v:Tableau m γ)(w:Tableau b δ)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (topLen:k=β.transpose.rowLens.length)
    (i:Fin ((t+m)+b))(hi:i∉Set.range (topLabels t m b)):
    k≤((joinThreeTableau s v w mid all) i).val.2:=by
  by_cases it:i.val<t+m
  · let j:Fin (t+m):=⟨i.val,it⟩
    have I:i=Fin.castAdd b j:=Fin.ext rfl
    have jt:t≤j.val:=by
      by_contra! h
      apply hi
      refine ⟨⟨j.val,h⟩,?_⟩
      exact Fin.ext rfl
    let l:Fin m:=⟨j.val-t,by omega⟩
    have J:j=Fin.natAdd t l:=by apply Fin.ext;change j.val=t+(j.val-t);omega
    rw [I,joinThreeTableau,joined_col_left_eq,J,topLen]
    exact joined_col_right s v mid l
  · let j:Fin b:=⟨i.val-(t+m),by omega⟩
    have I:i=Fin.natAdd (t+m) j:=by apply Fin.ext;change i.val=t+m+(i.val-(t+m));omega
    rw [I,joinThreeTableau]
    have L:=joined_col_right (joinedTableau s v mid) w all j
    rw [←mid,List.length_append,←topLen] at L
    omega

def threeWord {d:ℕ}(x:WordSpace t d)(y:WordSpace m d)(z:WordSpace b d):WordSpace ((t+m)+b) d:=
  positionProduct finSumFinEquiv.symm (positionProduct finSumFinEquiv.symm x y) z

theorem three_atom_words (atop s s':Tableau t β)(amid v v':Tableau m γ)
    (abot w w':Tableau b δ)(a:Tableau ((t+m)+b) α)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (ht:β.colLen 0≤D)(hm:γ.colLen 0≤D)(hb:δ.colLen 0≤D)(he:ε.colLen 0≤D)(ha:α.colLen 0≤D):
    threeWord (physicalRaw atop ht (atom atop s s'))
      (physicalRaw amid hm (atom amid v v'))
      (physicalRaw abot hb (atom abot w w')) =
      physicalRaw a ha (atom a (joinThreeTableau s v w mid all) (joinThreeTableau s' v' w' mid all)) :=by
  rw [physicalRaw_atom_words,physicalRaw_atom_words,physicalRaw_atom_words,physicalRaw_atom_words]
  rw [joinThreeTableau,joinThreeTableau,joined_polytabloid _ _ _ he hb ha,joined_polytabloid _ _ _ he hb ha,
      wordTensor_positionProduct,joined_polytabloid _ _ _ ht hm he,joined_polytabloid _ _ _ ht hm he,
      wordTensor_positionProduct]
  rfl

theorem three_atoms_in_packet_image (atop s s':Tableau t β)(amid v v':Tableau m γ)
    (abot w w':Tableau b δ)(a:Tableau ((t+m)+b) α)
    (mid:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (all:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (ht:β.colLen 0≤D)(hm:γ.colLen 0≤D)(hb:δ.colLen 0≤D)(he:ε.colLen 0≤D)(ha:α.colLen 0≤D)
    (botBound:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)(topLen:k=β.transpose.rowLens.length):
    threeWord (physicalRaw atop ht (atom atop s s'))
      (physicalRaw amid hm (atom amid v v'))
      (physicalRaw abot hb (atom abot w w'))∈
      Submodule.map (physicalRaw a ha).toLinearMap
        (packetSpace a k (Set.range (bottomLabels t m b)) (Set.range (topLabels t m b))) :=by
  rw [three_atom_words atop s s' amid v v' abot w w' a mid all ht hm hb he ha]
  apply Submodule.mem_map_of_mem
  apply Submodule.subset_span
  refine ⟨joinThreeTableau s v w mid all,joinThreeTableau s' v' w' mid all,rfl,?_,?_⟩
  · exact joinThree_bottom s v w mid all botBound
  · exact joinThree_outside_top s' v' w' mid all topLen

#print axioms three_atoms_in_packet_image
end
end KiwiLean.S0047.Allocation
