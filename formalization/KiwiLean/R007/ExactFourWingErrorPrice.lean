import KiwiLean.R007.ExactJointLateReserve
/-! All four wing errors can be read on their native Gibbs arrays
while both genuine partition areas remain fixed.  The same two atom
prices multiply the SUM of four ordinary wing errors, even if the
extra accepted subset couples all wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal
theorem late_swap_same_fiber {L w n:ℕ}(x:ArrayPair L)(v:ArrayPair w):
    v.swap∈lateFiber n x ↔ v∈lateFiber n x:=by
  rw [late_charge,late_charge]
  change (_+(tailWeight L v.2+tailWeight L v.1)=n) ↔ (_+(tailWeight L v.1+tailWeight L v.2)=n)
  rw [add_comm (tailWeight L v.2) (tailWeight L v.1)]

theorem late_shape_either (M:ℝ)(mp:0<M)(C:ℝ)(L N w n:ℕ)(Np:1≤N)
    (endp:((L+2*N:ℕ):ℝ)≤C*M)(x:ArrayPair L)(E F:Set (Fin (2*N+w)→ℕ)):
    let q:=boltzTilt M mp;let W:=tailWingLaw q L (2*N+w);let μ:=W.prod W
    μ {v|(v.1∈E ∨ v.2∈F) ∧ v∈lateFiber n x} ≤ atomFee C N*(W E+W F):=by
  intro q W μ
  let A:=fun (B:Set (Fin (2*N+w)→ℕ))=>{v:ArrayPair (2*N+w)|v.1∈B ∧ v∈lateFiber n x}
  have swap:MeasurePreserving Prod.swap μ μ:=Measure.measurePreserving_swap
  have K: {v:ArrayPair (2*N+w)|(v.1∈E ∨ v.2∈F) ∧ v∈lateFiber n x}⊆A E∪(Prod.swap ⁻¹' A F):=by
    rintro z ⟨h,hh⟩;rcases h with l|r
    · exact Or.inl ⟨l,hh⟩
    · exact Or.inr ⟨r,(late_swap_same_fiber x z).2 hh⟩
  apply (measure_mono K).trans
  apply (measure_union_le _ _).trans
  rw [swap.measure_preimage (Set.to_countable (A F)).measurableSet.nullMeasurableSet,mul_add]
  exact add_le_add (late_shape_first M mp C L N w n Np endp x E) (late_shape_first M mp C L N w n Np endp x F)

theorem true_four_bad_wings (M:ℝ)(mp:0<M)(C D:ℝ)(L N K w v n:ℕ)(Np:1≤N)(Kp:1≤K)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(x y:ArrayPair L)
    (A B:Set (Fin (2*N+w)→ℕ))(F G:Set (Fin (2*K+v)→ℕ))
    (E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M mp;let W:=tailWingLaw q L (2*N+w);let V:=tailWingLaw q L (2*K+v)
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
     {z|((z.1.1∈A ∨ z.1.2∈B) ∨ (z.2.1∈F ∨ z.2.2∈G)) ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*((W A+W B)+(V F+V G)):=by
  intro q W V
  let μ:=W.prod W;let ν:=V.prod V
  let U:=@lateFiber L (2*N+w) n x;let T:=@lateFiber L (2*K+v) n y
  let X:Set (ArrayPair (2*N+w)):={z|(z.1∈A∨z.2∈B) ∧ z∈U}
  let Y:Set (ArrayPair (2*K+v)):={z|(z.1∈F∨z.2∈G) ∧ z∈T}
  have sum: μ.prod ν ((X×ˢT)∪(U×ˢY)) ≤ (atomFee C N*atomFee D K)*((W A+W B)+(V F+V G)):=by
    apply (measure_union_le _ _).trans;rw [Measure.prod_prod,Measure.prod_prod]
    have k1:=mul_le_mul' (late_shape_either M mp C L N w n Np eN x A B) (late_shape_atom M mp D L K v n Kp eK y)
    have k2:=mul_le_mul' (late_shape_atom M mp C L N w n Np eN x) (late_shape_either M mp D L K v n Kp eK y F G)
    calc _≤_:=add_le_add k1 k2
         _=_:=by rw[mul_add (atomFee C N*atomFee D K)];ac_rfl
  refine (le_trans (measure_mono ?_) sum)
  rintro z ⟨hl,hu,ht,_⟩;rcases hl with l|r
  · exact Or.inl ⟨⟨l,hu⟩,ht⟩
  · exact Or.inr ⟨hu,⟨r,ht⟩⟩
#print axioms true_four_bad_wings
end KiwiLean.R007.BlockFourier.MacroBridge
