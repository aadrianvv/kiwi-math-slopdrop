import KiwiLean.R398.PeelClosedLift
import Mathlib.Topology.UrysohnsLemma

/-!
# Connected contact in a disk

Suppose a closed disk is the union of two connected closed pieces.
If their intersection splits, interpolate from zero to one on the
first piece and exponentiate one full turn. The map then extends by
one on the second piece. A logarithmic lift would be constant there
but differ by a full period between the two pieces of the contact.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter Metric Real Distortion
open scoped Topology
noncomputable section

theorem HasLogLift.unicoherent {A B : Set ℂ} (lift : HasLogLift (A ∪ B))
    (ca : IsClosed A) (cb : IsClosed B)
    (pa : IsPreconnected A) (pb : IsPreconnected B) : IsPreconnected (A ∩ B) := by
  classical
  apply isPreconnected_closed_iff.mpr
  rintro X Y cx cy cover ⟨x,⟨xa,xb⟩,xx⟩ ⟨y,⟨ya,yb⟩,yy⟩
  by_contra disjoint
  have sep : Disjoint ((A ∩ B) ∩ X) ((A ∩ B) ∩ Y) := by
    exact Set.disjoint_left.mpr fun z u v => disjoint ⟨z,u.1,u.2,v.2⟩
  obtain ⟨f,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
    ((ca.inter cb).inter cx) ((ca.inter cb).inter cy) sep
  let g := fun z => (f z:ℂ)*period
  have gc : Continuous g := by unfold g;fun_prop
  have gx : g x = 0 := by
    change (f x:ℂ)*period = 0
    rw [show f x = 0 from zero ⟨⟨xa,xb⟩,xx⟩,Complex.ofReal_zero,zero_mul]
  have gy : g y = period := by
    change (f y:ℂ)*period = period
    rw [show f y = 1 from one ⟨⟨ya,yb⟩,yy⟩,Complex.ofReal_one,one_mul]
  let F : ℂ → ℂ := fun z => if z ∈ A then Complex.exp (g z) else 1
  have av (z : ℂ) (hz : z ∈ A) : F z = Complex.exp (g z) := ite_eq_left hz
  have bv (z : ℂ) (hz : z ∈ B) : F z = 1 := by
    by_cases inA : z ∈ A
    · rw [av z inA]
      rcases cover ⟨inA,hz⟩ with tx|ty
      · simp [g,show f z = 0 from zero ⟨⟨inA,hz⟩,tx⟩]
      · simp [g,show f z = 1 from one ⟨⟨inA,hz⟩,ty⟩,period,Complex.exp_two_pi_mul_I]
    · exact ite_eq_right inA
  have fc : ContinuousOn F (A ∪ B) := by
    have left := (Complex.continuous_exp.comp gc).continuousOn.congr
      (show EqOn F (Complex.exp ∘ g) A from fun _ hz => av _ hz)
    have right := continuousOn_const.congr (show EqOn F (fun _ => 1) B from fun _ hz => bv _ hz)
    exact left.union_of_isClosed right ca cb
  have nz (z : ℂ) (_ : z ∈ A ∪ B) : F z ≠ 0 := by
    unfold F
    split
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  obtain ⟨G,cc,eq⟩ := lift F fc nz
  have xeq := constant_lift pa ((cc.mono subset_union_left).sub gc.continuousOn)
    (fun z hz => by
      rw [Pi.sub_apply,Complex.exp_sub,eq z (Or.inl hz),av z hz,div_self (Complex.exp_ne_zero _)]) xa ya
  have yeq := constant_lift pb (cc.mono subset_union_right)
    (fun z hz => (eq z (Or.inr hz)).trans (bv z hz)) xb yb
  simp only [Pi.sub_apply] at xeq
  rw [gx,gy,yeq] at xeq
  have impossible : period = 0 := sub_right_inj.mp xeq.symm
  have no := period_norm
  rw [impossible,norm_zero] at no
  exact two_pi_pos.ne no

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
