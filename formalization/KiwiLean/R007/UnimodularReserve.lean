import KiwiLean.R007.SkewReserve
/-! An integer, determinant-one transformation for two physical
partition sizes. Both charges are honest scalar lattice variables.
The skew wing's contribution to *all* cuts outside its band is either
zero or one constant equal to the negative skew charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

def integerCharge {d:ℕ} (w:Fin d→ℕ) (x:Fin d→ℕ):ℤ:=
  ∑i,((w i:ℕ):ℤ)*(x i:ℤ)
def skewDrift {d:ℕ} (c k:ℕ) (w:Fin d→ℕ) (x:Fin d→ℕ):ℤ:=
  ∑i,(((min k (c*w i):ℕ):ℤ)-((min k ((c+1)*w i):ℕ):ℤ))*(x i:ℤ)

theorem skewDrift_below {d c k:ℕ} (w:Fin d→ℕ) (x:Fin d→ℕ) (H:∀i,k≤c*w i):
    skewDrift c k w x=0:=by
  unfold skewDrift
  apply sum_eq_zero
  intro i _
  have K:k≤(c+1)*w i:=(H i).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  rw [min_eq_left (H i),min_eq_left K,sub_self,zero_mul]

theorem skewDrift_above {d c k:ℕ} (w:Fin d→ℕ) (x:Fin d→ℕ) (H:∀i,(c+1)*w i≤k):
    skewDrift c k w x= -integerCharge w x:=by
  unfold skewDrift integerCharge
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have K:c*w i≤k:=(Nat.mul_le_mul_right _ (Nat.le_succ c)).trans (H i)
  rw [min_eq_right K,min_eq_right (H i)]
  push_cast
  ring

theorem solve_two_areas (a b A B c U V:ℤ):
    (A+c*U+V=a ∧ B+(c+1)*U+V=b) ↔
      (U=b-a+A-B ∧ V=a-A-c*(b-a+A-B)) := by
  constructor
  · intro p
    have H:U=b-a+A-B:=by obtain ⟨p,q⟩:=p;linear_combination q-p
    exact ⟨H,by rw [←H];linear_combination p.1⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

/-- After taking all residual data to be fixed, the joint size target
is exactly a product of two singleton probabilities over integer
charges. This applies also to negative unattainable atoms (mass 0). -/
theorem conditional_two_charge_price {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U:X→ℤ) (V:Y→ℤ) (hU:Measurable U) (hV:Measurable V) (a b A B c:ℤ) :
    (μ.prod ν) {z| A+c*U z.1+V z.2=a ∧ B+(c+1)*U z.1+V z.2=b}=
      (μ.map U) {b-a+A-B}*(ν.map V) {a-A-c*(b-a+A-B)} := by
  have E: {z:X×Y| A+c*U z.1+V z.2=a ∧ B+(c+1)*U z.1+V z.2=b}=
          (U ⁻¹' {b-a+A-B}) ×ˢ (V ⁻¹' {a-A-c*(b-a+A-B)}) := by
    ext z;exact solve_two_areas a b A B c _ _
  rw [E,Measure.prod_prod,Measure.map_apply hU (measurableSet_singleton _),Measure.map_apply hV (measurableSet_singleton _)]

/-- Promote the price to a disintegration over a real residual
ensemble without requiring independence of an early or late test
after conditioning on the two physical areas. Upper cuts may depend
on the pinned U. -/
theorem residual_two_charge_price {Z X Y:Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Z] [Countable X] [Countable Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (ρ:Measure Z) (μ:Measure X) (ν:Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U:X→ℤ) (V:Y→ℤ) (A B:Z→ℤ) (c a b:ℤ) (S:Z→ℤ→Prop) [DecidablePred fun z=>S z (b-a+A z-B z)] :
    (ρ.prod (μ.prod ν)) {z|S z.1 (U z.2.1) ∧ A z.1+c*U z.2.1+V z.2.2=a ∧ B z.1+(c+1)*U z.2.1+V z.2.2=b}=
      ∫⁻z, (if S z (b-a+A z-B z) then (μ.map U) {b-a+A z-B z}*(ν.map V) {a-A z-c*(b-a+A z-B z)} else 0) ∂ρ := by
  classical
  rw [Measure.prod_apply (Set.to_countable _).measurableSet]
  apply lintegral_congr
  intro z
  let u:=b-a+A z-B z
  by_cases P:S z u
  · rw [ite_eq_left P]
    have E:{w:X×Y|S z (U w.1) ∧ A z+c*U w.1+V w.2=a ∧ B z+(c+1)*U w.1+V w.2=b}=
        {w|A z+c*U w.1+V w.2=a ∧ B z+(c+1)*U w.1+V w.2=b}:=by
      ext w
      constructor
      · exact fun H=>H.2
      · intro H;exact ⟨((solve_two_areas a b (A z) (B z) c _ _).mp H).1.symm ▸ P,H⟩
    change (μ.prod ν) {w:X×Y|S z (U w.1) ∧ A z+c*U w.1+V w.2=a ∧ B z+(c+1)*U w.1+V w.2=b}=_
    rw [E,conditional_two_charge_price μ ν U V (measurable_of_countable U) (measurable_of_countable V)]
  · rw [ite_eq_right P]
    change (μ.prod ν) {w:X×Y|S z (U w.1) ∧ A z+c*U w.1+V w.2=a ∧ B z+(c+1)*U w.1+V w.2=b}=0
    have E:{w:X×Y|S z (U w.1) ∧ A z+c*U w.1+V w.2=a ∧ B z+(c+1)*U w.1+V w.2=b}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w H
      have hu:U w.1=u:=((solve_two_areas a b (A z) (B z) c _ _).mp H.2).1
      exact P (hu ▸ (H.1 : S z (U w.1)))
    rw [E,measure_empty]

#print axioms skewDrift_below
#print axioms skewDrift_above
#print axioms conditional_two_charge_price
#print axioms residual_two_charge_price
end KiwiLean.R007.BlockFourier
