import KiwiLean.R007.PhysicalChargeIdentity
/-! Exact two-variable Boltzmann disintegration into two independent
one-dimensional integer atoms. The original source is the product of
the two actual partition-wing laws at arbitrary Durfee side lengths.
Rank-dependent events may depend on the residual and on the *pinned*
first charge, so no independence after area conditioning is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def peelBoth {r s d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (g:Fin s ↪ Fin d) (h:Fin s ↪ Fin f) (x:ArrayPair d × ArrayPair f):=
  let y:=peelWingPair e b (x.1.1,x.2.1)
  let z:=peelWingPair g h (x.1.2,x.2.2)
  ((y.1,z.1),(y.2,z.2))
open Classical in
theorem physical_two_charge_price {r s d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (g:Fin s ↪ Fin d) (h:Fin s ↪ Fin f) (u:Fin r→ℕ) (v:Fin s→ℕ) (c:ℕ)
    (E:∀i,(e i).val+1=c*u i) (B:∀i,(b i).val+1=(c+1)*u i)
    (G:∀j,(g j).val+1=v j) (H:∀j,(h j).val+1=v j) (a t:ℤ)
    (S:(ResPair e b × ResPair g h)→ℤ→Prop) :
    let A:=baseFirst e b g h
    let T:=baseSecond e b g h
    let k (z:ResPair e b × ResPair g h):=t-a+A z-T z
    ((pairLaw q d).prod (pairLaw q f))
      {x|(let p:=peelBoth e b g h x;S p.1 (integerCharge u p.2.1)) ∧
        (sizeOfArrays d x.1:ℤ)=a ∧ (sizeOfArrays f x.2:ℤ)=t} =
      ∫⁻z, (if S z (k z) then ((selectedMinLaw q e b).map (integerCharge u)) {k z}*
        ((selectedMinLaw q g h).map (integerCharge v)) {a-A z-(c:ℤ)*k z} else 0)
          ∂((residueLaw q e b).prod (residueLaw q g h)) := by
  classical
  intro A T k
  let R:=(residueLaw q e b).prod (residueLaw q g h)
  let X:=selectedMinLaw q e b
  let Y:=selectedMinLaw q g h
  let W:=(pairLaw q d).prod (pairLaw q f)
  let M:=peelBoth e b g h
  let C:Set ((ResPair e b × ResPair g h)×((Fin r→ℕ)×(Fin s→ℕ))):=
    {z|S z.1 (integerCharge u z.2.1) ∧ A z.1+(c:ℤ)*integerCharge u z.2.1+integerCharge v z.2.2=a ∧
        T z.1+((c:ℤ)+1)*integerCharge u z.2.1+integerCharge v z.2.2=t}
  have CC:{x:ArrayPair d×ArrayPair f|(let p:=peelBoth e b g h x;S p.1 (integerCharge u p.2.1)) ∧
        (sizeOfArrays d x.1:ℤ)=a ∧ (sizeOfArrays f x.2:ℤ)=t}=M ⁻¹' C := by
    ext x
    have Q:=actual_two_sizes e b g h u v c E B G H x
    change (S (M x).1 (integerCharge u (M x).2.1) ∧ _ ∧ _) ↔ S (M x).1 (integerCharge u (M x).2.1) ∧ _ ∧ _
    rw [Q.1,Q.2]
    rfl
  rw [CC]
  have P:MeasurePreserving M W (R.prod (X.prod Y)):=independent_physical_reserves q e b g h
  rw [P.measure_preimage ((Set.to_countable C).measurableSet.nullMeasurableSet)]
  exact residual_two_charge_price R X Y (integerCharge u) (integerCharge v) A T c a t S

#print axioms physical_two_charge_price
end KiwiLean.R007.BlockFourier
