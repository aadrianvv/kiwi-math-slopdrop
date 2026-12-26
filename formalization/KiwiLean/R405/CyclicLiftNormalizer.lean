import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic

/-! # A genuine covering automorphism normalizes the cyclic generator up to sign
No action on the ideal boundary is assumed. The integer is read from one fiber
of the original covering. Unique lifting propagates that integer over the
entire cover. Applying the same argument to the inverse forces the integer
to be a unit of ℤ, so the two Möbius normalizer calculations really apply.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
noncomputable section

/-- If the orbits of an infinite cyclic deck generator are precisely the
fibers, every based, continuous deck map is an actual power, not merely
pointwise conjugate to a power. -/
theorem covering_deck_power {E X:Type*} [TopologicalSpace E] [PreconnectedSpace E]
    [TopologicalSpace X] (p:E→X) (hp:IsCoveringMap p) (D:E≃ₜE)
    (fib:∀x y,p x=p y ↔ ∃k:ℤ,(D^k) x=y) (T:E≃ₜE) (hT:∀z,p (T z)=p z)
    (o:E) : ∃k:ℤ,T=D^k := by
  obtain ⟨k,hk⟩:=(fib o (T o)).mp (hT o).symm
  have hd:∀z,p ((D^k) z)=p z:=fun z=>((fib z _).mpr ⟨k,rfl⟩).symm
  have e:=hp.eq_of_comp_eq T.continuous (D^k).continuous
    (funext fun z=>(hT z).trans (hd z).symm) o hk.symm
  exact ⟨k,Homeomorph.ext (congrFun e)⟩

/-- A lift F of a *base automorphism* sends the true generator D to D or D⁻¹.
Only the explicit fibers and the infinite order of D are used. -/
theorem lifted_generator_sign {E X:Type*} [TopologicalSpace E] [PreconnectedSpace E]
    [TopologicalSpace X] (p:E→X) (hp:IsCoveringMap p) (D F:E≃ₜE) (f:X≃ₜX)
    (proj:∀z,p (F z)=f (p z)) (o:E)
    (fib:∀x y,p x=p y ↔ ∃k:ℤ,(D^k) x=y)
    (inf:Injective (fun k:ℤ=>D^k)) :
    (∀z,F (D z)=D (F z)) ∨ (∀z,F (D z)=D.symm (F z)) := by
  have down (z:E):p (D z)=p z:=((fib z _).mpr ⟨1,by simp⟩).symm
  have back (z:E):p (F⁻¹ z)=f⁻¹ (p z):=by
    apply f.injective
    simp only [Homeomorph.inv_apply,←proj,F.apply_symm_apply,f.apply_symm_apply]
  have A:∀z,p ((F*D*F⁻¹) z)=p z:=fun z=>by
    change p (F (D (F⁻¹ z)))=p z
    rw [proj,down,back]; exact f.apply_symm_apply (p z)
  have B:∀z,p ((F⁻¹*D*F) z)=p z:=fun z=>by
    change p (F⁻¹ (D (F z)))=p z
    rw [back,down,proj]; exact f.symm_apply_apply (p z)
  obtain ⟨k,hk⟩:=covering_deck_power p hp D fib _ A o
  obtain ⟨l,hl⟩:=covering_deck_power p hp D fib _ B o
  let C:=MulAut.conj F
  have Ck:C D=D^k:=hk
  have Cl:C (D^l)=D:= by
    rw [←hl];change F*(F⁻¹*D*F)*F⁻¹=D; group
  have kl:k*l=1:=inf (by change D^(k*l)=D^(1:ℤ); rw [zpow_mul,←Ck,←map_zpow,Cl,zpow_one])
  have cert (k:ℤ) (e:F*D*F⁻¹=D^k) (z:E): F (D z)=(D^k) (F z):=by
    have H:=congrArg (fun h:E≃ₜE=>h (F z)) e
    simpa only [Homeomorph.mul_apply,Homeomorph.inv_apply,Homeomorph.symm_apply_apply] using H
  rcases Int.eq_one_or_neg_one_of_mul_eq_one kl with plus|minus
  · exact Or.inl (fun z=> by simpa only [plus,zpow_one] using cert k hk z)
  · exact Or.inr (fun z=> by simpa only [minus,zpow_neg,zpow_one,Homeomorph.inv_apply] using cert k hk z)

#print axioms lifted_generator_sign
end
end KiwiLean.R405