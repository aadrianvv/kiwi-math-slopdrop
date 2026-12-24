import KiwiLean.R007.IndependentSizeReserve
/-! Genuine scalar and vector disintegration at *unequal* geometric
tilts. In the partition application the two weights are ci and (c+1)i.
The minimum has tilt q^((2c+1)i) and is exactly independent of the
signed residual, not only uncorrelated in a Gaussian limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def skewSuccess (p r:unitInterval):unitInterval:=⟨1-(1-(p:ℝ))*(1-(r:ℝ)),by
  constructor
  · exact sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr p.property.2) (sub_le_self _ r.property.1)).trans (sub_le_self _ p.property.1))
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr r.property.2))⟩

theorem skewSuccess_ne {p r:unitInterval} (hp:p≠0):skewSuccess p r≠0 := by
  have P:0<(p:ℝ):=lt_of_le_of_ne p.property.1 (fun h=> hp (Subtype.ext h.symm))
  have B:(1-(p:ℝ))*(1-(r:ℝ))≤1-(p:ℝ):=
    mul_le_of_le_one_right (sub_nonneg.mpr p.property.2) (sub_le_self _ r.property.1)
  have H:0<(skewSuccess p r:ℝ):=by change 0<1-(1-(p:ℝ))*(1-(r:ℝ));linarith
  exact fun E=>H.ne' (congrArg Subtype.val E)

def skewMass (p r:unitInterval) (t:ℤ):ℝ:=
  ((p:ℝ)*(r:ℝ)/(skewSuccess p r:ℝ))*(1-(p:ℝ))^t.toNat*(1-(r:ℝ))^(-t).toNat
theorem skewMass_nonneg (p r:unitInterval) (t:ℤ):0≤skewMass p r t:=by
  unfold skewMass
  positivity [p.property.1,r.property.1,(skewSuccess p r).property.1,sub_nonneg.mpr p.property.2,sub_nonneg.mpr r.property.2]
def skewLaw (p r:unitInterval):Measure ℤ:=
  Measure.sum fun t:ℤ=>ENNReal.ofReal (skewMass p r t) • Measure.dirac t

theorem unequal_scalar_price {p r:unitInterval} (hp:p≠0) (t:ℤ) (j:ℕ):
    (1-(p:ℝ))^(j+t.toNat)*(p:ℝ)*((1-(r:ℝ))^(j+(-t).toNat)*(r:ℝ))=
    skewMass p r t*((1-(skewSuccess p r:ℝ))^j*(skewSuccess p r:ℝ)) := by
  have nonzero:(skewSuccess p r:ℝ)≠0:=fun H=>skewSuccess_ne hp (Subtype.ext H)
  have decay:1-(skewSuccess p r:ℝ)=(1-(p:ℝ))*(1-(r:ℝ)):=sub_sub_cancel _ _
  rw [skewMass,decay,mul_pow,pow_add,pow_add]
  field_simp [nonzero]

theorem unequal_geometric_min (p r:unitInterval) (hp:p≠0) (hr:r≠0):
    MeasurePreserving splitPair ((geometricMeasure p).prod (geometricMeasure r))
      ((skewLaw p r).prod (geometricMeasure (skewSuccess p r))) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun z=>?_)⟩
  rcases z with ⟨t,j⟩
  have E:splitPair ⁻¹' {(t,j)}={splitPair.symm (t,j)}:=by
    ext z;change splitPair z=(t,j) ↔ z=splitPair.symm (t,j)
    exact splitPair.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),E]
  change ((geometricMeasure p).prod (geometricMeasure r)) {(j+t.toNat,j+(-t).toNat)}=_
  rw [←singleton_prod_singleton,Measure.prod_prod,←singleton_prod_singleton,Measure.prod_prod,
     skewLaw,Measure.sum_smul_dirac_singleton,geometricMeasure_singleton hp,geometricMeasure_singleton hr,
     geometricMeasure_singleton (skewSuccess_ne hp),←ENNReal.ofReal_mul (geometricMeasure_nonneg p _),
     ←ENNReal.ofReal_mul (skewMass_nonneg p r t)]
  exact congrArg ENNReal.ofReal (unequal_scalar_price hp t j)

theorem skewLaw_prob {p r:unitInterval} (hp:p≠0) (hr:r≠0):IsProbabilityMeasure (skewLaw p r):=by
  have H:=congrArg (fun μ:Measure (ℤ×ℕ)=>μ univ) (unequal_geometric_min p r hp hr).map_eq
  rw [measure_univ,←Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=geometricMeasure (skewSuccess p r)),mul_one] at H
  exact ⟨H.symm⟩

theorem skew_row_independence {d:ℕ} (p r:Fin d→unitInterval)
    (hp:∀i,p i≠0) (hr:∀i,r i≠0):
    MeasurePreserving (@splitRows d)
       ((Measure.pi fun i=>geometricMeasure (p i)).prod (Measure.pi fun i=>geometricMeasure (r i)))
       ((Measure.pi fun i=>skewLaw (p i) (r i)).prod (Measure.pi fun i=>geometricMeasure (skewSuccess (p i) (r i)))) := by
  let G(i:Fin d):Measure ℕ:=geometricMeasure (p i)
  let H(i:Fin d):Measure ℕ:=geometricMeasure (r i)
  let D(i:Fin d):Measure ℤ:=skewLaw (p i) (r i)
  let L(i:Fin d):Measure ℕ:=geometricMeasure (skewSuccess (p i) (r i))
  have pd(i:Fin d):IsProbabilityMeasure (D i):=skewLaw_prob (hp i) (hr i)
  have pg(i:Fin d):IsProbabilityMeasure (G i):=by dsimp [G];infer_instance
  have ph(i:Fin d):IsProbabilityMeasure (H i):=by dsimp [H];infer_instance
  have pl(i:Fin d):IsProbabilityMeasure (L i):=by dsimp [L];infer_instance
  have A:=measurePreserving_arrowProdEquivProdArrow ℕ ℕ (Fin d) G H
  have B:=measurePreserving_arrowProdEquivProdArrow ℤ ℕ (Fin d) D L
  exact B.comp ((measurePreserving_pi (fun i=>(G i).prod (H i)) (fun i=>(D i).prod (L i))
    (fun i=>unequal_geometric_min (p i) (r i) (hp i) (hr i))).comp A.symm)

def atWeight (q:Tilt) (a:ℕ) :unitInterval:=geomSuccess q (a-1)
theorem skew_decay (q:Tilt) {a b:ℕ} (ha:0<a) (hb:0<b):
    skewSuccess (atWeight q a) (atWeight q b)=atWeight q (a+b) := by
  apply Subtype.ext
  change 1-(1-(1-(q:ℝ)^((a-1)+1)))*(1-(1-(q:ℝ)^((b-1)+1)))=1-(q:ℝ)^((a+b-1)+1)
  rw [sub_sub_cancel,sub_sub_cancel,show a-1+1=a by omega,show b-1+1=b by omega,
    show a+b-1+1=a+b by omega,pow_add]

#print axioms unequal_geometric_min
#print axioms skew_row_independence
end KiwiLean.R007.BlockFourier
