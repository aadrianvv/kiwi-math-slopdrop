import KiwiLean.R398.PeelTileComponents

/-!
# From a pointed map to the normalized disk chart

The inverse is forced on the compact closure and agrees on the
interior with the holomorphic inverse. One rotation of the source
makes the derivative positive without changing its modulus.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace TileDomain

theorem inverse_continuous {f : ℂ → ℂ} {X Y : Set ℂ} (compact : IsCompact X)
    (cont : ContinuousOn f X) (bij : BijOn f X Y) :
    ContinuousOn (Function.invFunOn f X) Y := by
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp compact
  let e : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := bij.equiv f)
    (cont.mapsToRestrict bij.mapsTo)
  rw [continuousOn_iff_continuous_domRestrict]
  have eq : Y.domRestrict (Function.invFunOn f X) = fun y => (e.symm y).val := by
    funext y
    have mem : f (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact (show Function.invFunOn f X y.val = _ by
      rw [← mem];exact bij.invOn_invFunOn.1 (e.symm y).property)
  rw [eq]
  exact continuous_subtype_val.comp e.symm.continuous

theorem normalized {V : Set Site} {g p : ℂ → ℂ}
    (zero : g 0 = 0) (reg : DiffContOnCl ℂ g (ball 0 1))
    (back : DiffContOnCl ℂ p (tileRegion V))
    (into : MapsTo g (ball 0 1) (tileRegion V)) (onto : MapsTo p (tileRegion V) (ball 0 1))
    (left : LeftInvOn p g (closedBall 0 1)) (right : LeftInvOn g p (closure (tileRegion V))) :
    Nonempty (DiskMap V) := by
  have gd := reg.1.differentiableAt (ball_mem_nhds (0:ℂ) zero_lt_one)
  have pd := back.1.differentiableAt (isOpen_interior.mem_nhds (into (mem_ball_self zero_lt_one)))
  have eq : p ∘ g =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact left hz
  have slope := eq.deriv_eq
  rw [(pd.hasDerivAt.comp 0 gd.hasDerivAt).deriv,deriv_id] at slope
  have nz : deriv g 0 ≠ 0 := by intro h;rw [h,mul_zero] at slope;exact zero_ne_one slope
  let a := (‖deriv g 0‖:ℂ) / deriv g 0
  have unit : ‖a‖ = 1 := by
    unfold a
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr nz)]
  have an : a ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  let r := fun z => a*z
  have rd : Differentiable ℂ r := by unfold r;fun_prop
  have rot : MapsTo r (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz
    simpa only [r,mem_ball,dist_zero_right,norm_mul,unit,one_mul] using hz
  have rot' := rot.closure rd.continuous
  rw [closure_ball _ one_ne_zero] at rot'
  refine ⟨⟨g ∘ r,fun z => a⁻¹*p z,by simp [r,zero],
    ⟨reg.1.comp rd.differentiableOn rot,reg.2.comp rd.continuous.continuousOn
      (rot.closure rd.continuous)⟩,
    ⟨back.1.const_mul _,back.2.const_mul _⟩,into.comp rot,?_,?_,?_,?_⟩⟩
  · intro z hz
    have h := onto hz
    simpa only [mem_ball,dist_zero_right,norm_mul,norm_inv,unit,inv_one,one_mul] using h
  · intro z hz
    change a⁻¹*p (g (r z)) = z
    rw [left (rot' hz)]
    exact inv_mul_cancel_left₀ an _
  · intro z hz
    change g (a*(a⁻¹*p z)) = z
    rw [mul_inv_cancel_left₀ an,right hz]
  · have rd0 : HasDerivAt r a 0 :=
      ((hasDerivAt_id' (0:ℂ)).const_mul a).congr_deriv (mul_one _)
    have hd : HasDerivAt g (deriv g 0) (r 0) := by simpa [r] using gd.hasDerivAt
    refine ⟨‖deriv g 0‖,norm_pos_iff.mpr nz,?_⟩
    rw [(hd.comp 0 rd0).deriv,mul_comm]
    exact div_mul_cancel₀ _ nz

end TileDomain
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
