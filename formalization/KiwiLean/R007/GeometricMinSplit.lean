import KiwiLean.R007.GeometricArrays
/-! Exact disintegration of two iid geometric counts into signed
contrast and a fresh geometric minimum. This scalar bijection keeps
both counts, not merely their difference. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def splitPair : (ℕ×ℕ) ≃ (ℤ×ℕ) where
  toFun z:=((z.1:ℤ)-(z.2:ℤ),min z.1 z.2)
  invFun z:=(z.2+z.1.toNat,z.2+(-z.1).toNat)
  left_inv z:=by rcases z with ⟨x,y⟩;dsimp;ext <;> dsimp <;> omega
  right_inv z:=by rcases z with ⟨t,j⟩;dsimp;ext <;> dsimp <;> omega

def minSuccess (p:unitInterval):unitInterval:=⟨1-(1-(p:ℝ))^2,by
   have h:=p.property;constructor <;> nlinarith [sq_nonneg (1-(p:ℝ)),mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

theorem minSuccess_ne {p:unitInterval} (hp:p≠0):minSuccess p≠0 := by
  have P:0<(p:ℝ):=by
    apply lt_of_le_of_ne p.property.1
    exact fun h=>hp (Subtype.ext h.symm)
  have he:0<1-(1-(p:ℝ))^2:=by
    have Q:0<2-(p:ℝ):=by linarith [p.property.2]
    nlinarith [mul_pos P Q]
  exact fun H=>he.ne' (congrArg Subtype.val H)

def absCount (t:ℤ):ℕ:=t.toNat+(-t).toNat
def signedMass (p:unitInterval) (t:ℤ):ℝ:=
  ((p:ℝ)/(1+(1-(p:ℝ))))*(1-(p:ℝ))^(absCount t)

theorem signedMass_nonneg (p:unitInterval) (t:ℤ):0≤signedMass p t:=by
  dsimp [signedMass];positivity [p.property.1,sub_nonneg.mpr p.property.2]

def signedLaw (p:unitInterval):Measure ℤ:=
  Measure.sum (fun t:ℤ=>ENNReal.ofReal (signedMass p t) • Measure.dirac t)

theorem signedLaw_atom (p:unitInterval) (t:ℤ):signedLaw p {t}=ENNReal.ofReal (signedMass p t):=by
  rw [signedLaw,Measure.sum_smul_dirac_singleton]

theorem scalar_split_mass (p:unitInterval) (t:ℤ) (j:ℕ) :
    (1-(p:ℝ))^(j+t.toNat)*(p:ℝ)*((1-(p:ℝ))^(j+(-t).toNat)*(p:ℝ)) =
    signedMass p t *((1-((minSuccess p):ℝ))^j*((minSuccess p):ℝ)) := by
  let r:=1-(p:ℝ)
  have R:0≤r:=sub_nonneg.mpr p.property.2
  have hd:1+r≠0:=by positivity
  change r^(j+t.toNat)*(p:ℝ)*(r^(j+(-t).toNat)*(p:ℝ))=
    ((p:ℝ)/(1+r)*r^(t.toNat+(-t).toNat))*((1-(1-r^2))^j*(1-r^2))
  rw [sub_sub_cancel,pow_right_comm r 2 j]
  simp only [pow_add]
  have F:(p:ℝ)/(1+r)*(1-r^2)=(p:ℝ)^2:=by field_simp;dsimp [r];ring
  linear_combination (r^j)^2*r^t.toNat*r^(-t).toNat*(-F)

/-- Actual joint law, including a real probability law on all signed
contrasts; the independent minimum has twice the exponential tilt. -/
theorem geometric_pair_split (p:unitInterval) (hp:p≠0) :
    ((geometricMeasure p).prod (geometricMeasure p)).map splitPair =
      (signedLaw p).prod (geometricMeasure (minSuccess p)) := by
  apply Measure.ext_of_singleton
  rintro ⟨t,j⟩
  have E:splitPair ⁻¹' {(t,j)}={splitPair.symm (t,j)}:=by
    ext z;change splitPair z=(t,j) ↔ z=splitPair.symm (t,j)
    exact splitPair.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),E]
  change ((geometricMeasure p).prod (geometricMeasure p)) {(j+t.toNat,j+(-t).toNat)}= _
  rw [←singleton_prod_singleton,Measure.prod_prod,←singleton_prod_singleton,Measure.prod_prod,signedLaw_atom,
    geometricMeasure_singleton hp,geometricMeasure_singleton hp,
    geometricMeasure_singleton (minSuccess_ne hp),
    ←ENNReal.ofReal_mul (geometricMeasure_nonneg p _),
    ←ENNReal.ofReal_mul (signedMass_nonneg p t)]
  exact congrArg ENNReal.ofReal (scalar_split_mass p t j)

theorem signedLaw_prob (p:unitInterval) (hp:p≠0):IsProbabilityMeasure (signedLaw p):=by
  have H:=congrArg (fun μ:Measure (ℤ×ℕ)=>μ univ) (geometric_pair_split p hp)
  rw [measure_univ,←Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=geometricMeasure (minSuccess p)),mul_one] at H
  exact ⟨H.symm⟩

#print axioms geometric_pair_split
end KiwiLean.R007.BlockFourier
