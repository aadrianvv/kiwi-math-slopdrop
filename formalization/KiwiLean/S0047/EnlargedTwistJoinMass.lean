import KiwiLean.S0047.EnlargedTwistJoinCuts
/-! Genuine physical masses on both ordered cut prefixes, for arbitrary
vectors of the full three-factor local tensor product. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation Equiv Finset
open scoped TensorProduct
variable {t m b d:ℕ}
variable {X Y Z:Type*}[AddCommGroup X][Module ℂ X][AddCommGroup Y][Module ℂ Y][AddCommGroup Z][Module ℂ Z]

def joinedThree (u:X→ₗ[ℂ]WordSpace t d)(v:Y→ₗ[ℂ]WordSpace m d)(w:Z→ₗ[ℂ]WordSpace b d):
    (X⊗[ℂ]Y)⊗[ℂ]Z→ₗ[ℂ]WordSpace ((t+m)+b) d :=
  joined (twistSplitEquiv (t+m) b) (joined (twistSplitEquiv t m) u v) w

theorem joined_total_mass {n l r:ℕ}(e:Fin n≃Fin l⊕Fin r)
    (u:X→ₗ[ℂ]WordSpace l d)(v:Y→ₗ[ℂ]WordSpace r d)(W:Fin d→ℕ)(s q:ℕ)
    (um:∀x w,u x w≠0→(∑i,W (w i))=s)(vm:∀y w,v y w≠0→(∑i,W (w i))=q)
    (z:X⊗[ℂ]Y)(w:Fin n→Fin d)(nz:joined e u v z w≠0):(∑i,W (w i))=s+q:=by
  by_contra bad
  apply nz
  clear nz
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [joined_pure]
    change u x (leftWord e w)*v y (rightWord e w)=0
    by_contra ne
    apply bad
    calc (∑i,W (w i)) = ∑ j:Fin l⊕Fin r,W (w (e.symm j)) := (Equiv.sum_comp e.symm (fun i=>W (w i))).symm
      _ = (∑i,W (leftWord e w i))+(∑i,W (rightWord e w i)) := Fintype.sum_sum_type _
      _ = s+q := congrArg₂ (·+·) (um x _ (left_ne_zero_of_mul ne)) (vm y _ (right_ne_zero_of_mul ne))
  | add z y ih jh =>rw [map_add,Pi.add_apply,ih,jh,add_zero]

theorem top_cut_sum (W:Fin d→ℕ)(w:Fin ((t+m)+b)→Fin d):
    (∑j∈threeCuts t m b false,W (w j))=
      ∑i∈foot (twistSplitEquiv t m),W (leftWord (twistSplitEquiv (t+m) b) w i):=by
  change (∑j∈univ.map (topLabels t m b),W (w j))=_
  rw [Finset.sum_map,foot_sum]
  rfl

theorem three_cut_mass (u:X→ₗ[ℂ]WordSpace t d)(v:Y→ₗ[ℂ]WordSpace m d)(w:Z→ₗ[ℂ]WordSpace b d)
    (W:Fin d→ℕ)(s q:ℕ)
    (um:∀x z,u x z≠0→(∑i,W (z i))=s)(vm:∀y z,v y z≠0→(∑i,W (z i))=q)
    (z:(X⊗[ℂ]Y)⊗[ℂ]Z)(v':Fin ((t+m)+b)→Fin d)(nz:joinedThree u v w z v'≠0):
    ∀i:Bool,(∑j∈threeCuts t m b i,W (v' j))=if i then s+q else s:=by
  intro i
  cases i
  · rw [ite_eq_right Bool.false_ne_true,top_cut_sum]
    by_contra bad
    apply nz
    clear nz
    induction z using TensorProduct.inductionOn with
    | tmul x y=>
      unfold joinedThree
      rw [joined_pure]
      change joined (twistSplitEquiv t m) u v x (leftWord (twistSplitEquiv (t+m) b) v')*
        w y (rightWord (twistSplitEquiv (t+m) b) v')=0
      by_contra ne
      apply bad
      exact joined_mass (twistSplitEquiv t m) u v W s um x _ (left_ne_zero_of_mul ne)
    | add z y ih jh=>rw [map_add,Pi.add_apply,ih,jh,add_zero]
  · change (∑j∈foot (twistSplitEquiv (t+m) b),W (v' j))=s+q
    exact joined_mass (twistSplitEquiv (t+m) b) _ w W (s+q)
      (fun x z ne=>joined_total_mass (twistSplitEquiv t m) u v W s q um vm x z ne) z v' nz

#print axioms three_cut_mass
end
end KiwiLean.S0047.IntervalPacket
