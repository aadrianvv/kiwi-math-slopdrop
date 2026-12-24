import RationalSliceCoordinates
namespace KiwiLean.P3a
open MvPolynomial Filter
open scoped Topology

/-- Root-sharing on an open domain forces the prime denominator to be
zero-free there, given a shear making its last-axis leading coefficient constant. -/
theorem rational_shear_zero_free {σ : Type*}
    (P Q : MvPolynomial (Option σ) ℚ) (hi : Irreducible P) (hnd : ¬P∣Q)
    (u : σ→ℚ) (lc : ℚ) (hlc : lc≠0)
    (hP : (optionEquivLeft ℚ σ (axisShear u P)).leadingCoeff=MvPolynomial.C lc)
    (U : Set (Option σ→ℂ)) (hU : IsOpen U)
    (hshared : ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℚ ℂ) x P=0 →
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) x Q=0) :
    ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℚ ℂ) x P≠0 := by
  classical
  intro x hx hr
  let z := x none
  let t (i : σ) := x (some i)-(u i:ℂ)*z
  let f (y : (σ→ℂ) × ℂ) (o : Option σ) : ℂ :=
    o.elim y.2 (fun i => y.1 i+(u i:ℂ)*y.2)
  have hc : Continuous f := by
    apply continuous_pi
    intro o
    cases o with
    | none => exact continuous_snd
    | some i =>
      exact ((continuous_apply i).comp continuous_fst).add (continuous_const.mul continuous_snd)
  have hfx : f (t,z)=x := by
    funext o
    cases o with
    | none => rfl
    | some i => simp [f,t]
  have hM : f ⁻¹' U ∈ nhds (t,z) :=
    (hU.preimage hc).mem_nhds (show f (t,z) ∈ U from hfx.symm ▸ hx)
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hM
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hT
  let L := (axisShear u).trans (optionEquivLeft ℚ σ)
  let V := L P
  let W := L Q
  have hV : V.leadingCoeff=MvPolynomial.C lc := hP
  have hpr : V.IsPrimitive := by
    intro a ha
    have H := map_dvd (Polynomial.leadingCoeffHom (R:=MvPolynomial σ ℚ)) ha
    rw [Polynomial.leadingCoeffHom_apply,Polynomial.leadingCoeffHom_apply,Polynomial.leadingCoeff_C,hV] at H
    exact isUnit_of_dvd_unit H (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hlc))
  have hir : Irreducible V := hi.map L
  have hnd' : ¬V∣W := fun h => hnd (by simpa only [V,W,AlgEquiv.symm_apply_apply] using map_dvd L.symm h)
  have hlocal : ∀ᶠ y in nhds t, ∀ a, ‖z-a‖<ε →
      (specializeRationalSlice V y).IsRoot a → (specializeRationalSlice W y).IsRoot a := by
    filter_upwards [hS] with y hy
    intro a ha hr'
    have hzT : a∈T := hball (by
      rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev]
      exact ha)
    have hfx' := hST (show (y,a)∈S×ˢT from ⟨hy,hzT⟩)
    have he := eval_rational_sheared_axis_slice u P y a
    have he' := eval_rational_sheared_axis_slice u Q y a
    change (specializeRationalSlice V y).eval a = 0 at hr'
    change (specializeRationalSlice W y).eval a = 0
    change (specializeRationalSlice W y).eval a = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (f (y,a)) Q at he'
    rw [he']
    apply hshared _ hfx'
    exact he.symm.trans hr'
  apply rational_slice_zero_free V W hpr hir hnd' lc hlc hV t z ε hε hlocal
  change (specializeRationalSlice V t).eval z=0
  have he := eval_rational_sheared_axis_slice u P t z
  change (specializeRationalSlice V t).eval z = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (f (t,z)) P at he
  rw [he,hfx]
  exact hr

#print axioms rational_shear_zero_free
end KiwiLean.P3a
