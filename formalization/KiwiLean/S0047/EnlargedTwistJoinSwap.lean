import KiwiLean.S0047.EnlargedTwistJoinThreeAtoms
import OAI.RepresentationTheory.Saxl.PositionTensor
/-! Transpositions internal to the literal top/bottom label blocks commute
with the three-position tensor product, not just with a masked projection. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl Equiv
variable {n l r:ℕ}
lemma sumPerm_swap_left (e:Fin n≃Fin l⊕Fin r)(i j:Fin l):
    sumPerm e (Equiv.swap i j) 1=Equiv.swap (e.symm (Sum.inl i)) (e.symm (Sum.inl j)):=by
  apply Equiv.ext
  intro x
  obtain ⟨z,rfl⟩:=e.symm.surjective x
  cases z with
  | inl q=>
    rw [sumPerm_left]
    by_cases h:q=i
    · subst q;rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    by_cases h':q=j
    · subst q;rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne]
    · exact fun E=>h (Sum.inl.inj (e.symm.injective E))
    · exact fun E=>h' (Sum.inl.inj (e.symm.injective E))
  | inr q=>
    rw [sumPerm_right,Equiv.Perm.one_apply,Equiv.swap_apply_of_ne_of_ne]
    · intro E;cases e.symm.injective E
    · intro E;cases e.symm.injective E

lemma sumPerm_swap_right (e:Fin n≃Fin l⊕Fin r)(i j:Fin r):
    sumPerm e 1 (Equiv.swap i j)=Equiv.swap (e.symm (Sum.inr i)) (e.symm (Sum.inr j)):=by
  apply Equiv.ext
  intro x
  obtain ⟨z,rfl⟩:=e.symm.surjective x
  cases z with
  | inl q=>
    rw [sumPerm_left,Equiv.Perm.one_apply,Equiv.swap_apply_of_ne_of_ne]
    · intro E;cases e.symm.injective E
    · intro E;cases e.symm.injective E
  | inr q=>
    rw [sumPerm_right]
    by_cases h:q=i
    · subst q;rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    by_cases h':q=j
    · subst q;rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne]
    · exact fun E=>h (Sum.inr.inj (e.symm.injective E))
    · exact fun E=>h' (Sum.inr.inj (e.symm.injective E))

theorem threeWord_top_swap {t m b d:ℕ}(x:WordSpace t d)(y:WordSpace m d)(z:WordSpace b d)(i j:Fin t):
    wordRep ((t+m)+b) d (Equiv.swap (topLabels t m b i) (topLabels t m b j)) (threeWord x y z)=
      threeWord (wordRep t d (Equiv.swap i j) x) y z :=by
  let e:Fin (t+m)≃Fin t⊕Fin m:=finSumFinEquiv.symm
  let f:Fin ((t+m)+b)≃Fin (t+m)⊕Fin b:=finSumFinEquiv.symm
  have E:sumPerm f (sumPerm e (Equiv.swap i j) 1) 1=
      Equiv.swap (topLabels t m b i) (topLabels t m b j):=by
    rw [sumPerm_swap_left,sumPerm_swap_left]
    rfl
  change wordRep _ _ _ (positionProduct f (positionProduct e x y) z)=positionProduct f (positionProduct e _ y) z
  rw [←E,positionProduct_equivariant,positionProduct_equivariant]
  simp

theorem threeWord_bottom_swap {t m b d:ℕ}(x:WordSpace t d)(y:WordSpace m d)(z:WordSpace b d)(i j:Fin b):
    wordRep ((t+m)+b) d (Equiv.swap (bottomLabels t m b i) (bottomLabels t m b j)) (threeWord x y z)=
      threeWord x y (wordRep b d (Equiv.swap i j) z) :=by
  let e:Fin (t+m)≃Fin t⊕Fin m:=finSumFinEquiv.symm
  let f:Fin ((t+m)+b)≃Fin (t+m)⊕Fin b:=finSumFinEquiv.symm
  have E:sumPerm f 1 (Equiv.swap i j)=
      Equiv.swap (bottomLabels t m b i) (bottomLabels t m b j):=by rw [sumPerm_swap_right];rfl
  change wordRep _ _ _ (positionProduct f (positionProduct e x y) z)=positionProduct f (positionProduct e x y) _
  rw [←E,positionProduct_equivariant]
  simp

#print axioms threeWord_top_swap
#print axioms threeWord_bottom_swap
end
end KiwiLean.S0047.Allocation
