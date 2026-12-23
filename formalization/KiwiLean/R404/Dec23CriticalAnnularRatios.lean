import KiwiLean.R404.Dec23DefectDyadicPrice
import KiwiLean.R404.Dec23PhysicalArmWindows
/-! Critical sharp one-root order plus the critical quasi-multiplicative
lower gluing inequality implies a *uniform, exact-exponent* two-scale
upper. The first radius at which the paper applies may be arbitrarily
large. It is not replaced by radius 0 or by an unproved positivity
of the paper event at the smallest radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Filter Pivotal PhysicalArm KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

theorem sharp_ratio_from_rooted {e S a A G:ℝ}(q:ℝ→ℝ)(P:ℝ→ℝ→ℝ)(a0:0<a)(G0:0≤G)
    (positive:∀s t,0≤P s t)(root:∀ᶠ u:ℝ in atTop,a≤q u*u^e ∧ q u*u^e≤A)
    (glue:∀s t:ℝ,S≤s→s<t→q s*P s t≤G*q t):
    ∃r:ℝ,1≤r ∧ ∀s t:ℝ,r≤s→s<t→P s t≤(G*A/a)*(s/t)^e:=by
  obtain ⟨R,H⟩:=eventually_atTop.mp root
  let r:=max 1 (max S R)
  have r1:1≤r:=le_max_left _ _
  have sr:S≤r:=(le_max_left _ _).trans (le_max_right _ _)
  have rr:R≤r:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r,r1,?_⟩
  intro s t rs st
  have sp:0<s:=zero_lt_one.trans_le (r1.trans rs)
  have tp:=sp.trans st
  have se:=Real.rpow_pos_of_pos sp e
  have te:=Real.rpow_pos_of_pos tp e
  have h : a*P s t*t^e≤G*A*s^e:=by
    calc _≤(q s*s^e)*P s t*t^e:=mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (H _ (rr.trans rs)).1 (positive _ _)) te.le
         _=(q s*P s t)*t^e*s^e:=by ring
         _≤(G*q t)*t^e*s^e:=mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right (glue s t (sr.trans rs) st) te.le) se.le
         _=G*(q t*t^e)*s^e:=by ring
         _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H _ ((rr.trans rs).trans st.le)).2 G0) se.le
  rw [Real.div_rpow sp.le tp.le]
  calc _=(a*P s t*t^e)/(a*t^e):=by field_simp [a0.ne',te.ne']
       _≤(G*A*s^e)/(a*t^e):=div_le_div_of_nonneg_right h (mul_nonneg a0.le te.le)
       _=_:=by ring

theorem all_colours_to_euclidean {D:ℝ→Set Site}{B:ℝ}(disks:DiskMasks D B)(k:ℕ)(kp:0<k)
    (p:Icc (0:ℝ) 1)(z:Site){s u t:ℕ}(su:s≤u)(sp:1≤u)(wide:2*(padding B)^2*(u:ℝ)≤(t:ℝ)):
    phaseCost p k z s t≤weight D p (k+2) (padding B*(u:ℝ)) ((t:ℝ)/padding B):=by
  have safe:=safe_band disks.error_nonneg (by exact_mod_cast sp:(1:ℝ)≤u) wide
  have inc:phaseEvent k z s t⊆shiftConfig z ⁻¹' PhysicalArm.event D (k+2) (padding B*(u:ℝ)) ((t:ℝ)/padding B):=by
    rintro w ⟨W⟩
    let C:=fun i:Fin k⊕Fin 2=>pivotalColors w i∩(boxAround z (s-1))ᶜ
    let U:ColorArmBundle (Fin k⊕Fin 2) C z u t:={W with starts:=fun i=>(show latticeDist z (W.source i)≤s from W.starts i).trans su}
    let col:Fin k⊕Fin 2→Bool:=Sum.elim (fun _=>true) (fun _=>false)
    exact crop_box disks (finSumFinEquiv:Fin k⊕Fin 2≃Fin (k+2)).symm C U col
      ⟨Sum.inl ⟨0,kp⟩,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) x hx <;> exact hx.1) sp wide
  exact (measureReal_mono inc (measure_ne_top _ _)).trans_eq (prob_preimage p z (PhysicalArm.measurable disks _ _ _ safe.leave))

theorem late_disk_to_all_annuli {D:ℝ→Set Site}{B:ℝ}(disks:DiskMasks D B)(k:ℕ)(kp:0<k)
    (p:Icc (0:ℝ) 1){S C e:ℝ}(e0:0≤e)
    (raw:∀u v:ℝ,S≤u→u<v→weight D p (k+2) u v≤C*(u/v)^e):
    ∃K:ℝ,1≤K ∧ ∀z:Site,∀s t:ℕ,1≤s→s≤t→phaseCost p k z s t≤K*((s:ℝ)/t)^e:=by
  let m:=max 1 ⌈S⌉₊
  let d:=padding B
  have m1:1≤m:=le_max_left _ _
  have mr:(1:ℝ)≤m:=by exact_mod_cast m1
  have Ssmall:S≤(m:ℝ):=(Nat.le_ceil S).trans (by exact_mod_cast (le_max_right 1 ⌈S⌉₊))
  have d1:(1:ℝ)≤d:=(by norm_num:(1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  let A:=max 1 C*(2*d^2)^e
  have A1:1≤A:=one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow (by nlinarith only [d1,sq_nonneg (d-1)]) e0)
  refine ⟨A*(m:ℝ)^e,one_le_mul_of_one_le_of_one_le A1 (Real.one_le_rpow mr e0),?_⟩
  intro z s t s1 st
  have sn:0<(s:ℝ):=by exact_mod_cast (zero_lt_one.trans_le s1)
  have tn:0<(t:ℝ):=by exact_mod_cast (zero_lt_one.trans_le (s1.trans st))
  have ms:1≤m*s:=one_le_mul_of_one_le_of_one_le m1 s1
  have gain:s≤m*s:=Nat.le_mul_of_pos_left _ (zero_lt_one.trans_le m1)
  have prop:(phaseCost p k z s t)≤A*(((m*s:ℕ):ℝ)/t)^e:=by
    apply six_cost d1 e0 (by exact_mod_cast (zero_lt_one.trans_le ms)) tn measureReal_le_one
    intro wide
    have msr:(1:ℝ)≤((m*s:ℕ):ℝ):=by exact_mod_cast ms
    have sa:=safe_band disks.error_nonneg msr wide
    have gate:S≤d*((m*s:ℕ):ℝ):=by
      have mR:(m:ℝ)≤((m*s:ℕ):ℝ):=by exact_mod_cast (Nat.le_mul_of_pos_right m (zero_lt_one.trans_le s1))
      exact (Ssmall.trans mR).trans (le_mul_of_one_le_left (zero_le_one.trans msr) d1)
    exact (all_colours_to_euclidean disks k kp p z gain ms wide).trans (raw _ _ gate sa.ordered)
  apply prop.trans_eq
  rw [Nat.cast_mul,mul_div_assoc,Real.mul_rpow (zero_le_one.trans mr) (div_nonneg sn.le tn.le),←mul_assoc]

#print axioms sharp_ratio_from_rooted
#print axioms all_colours_to_euclidean
#print axioms late_disk_to_all_annuli
end KiwiLean.R404.Triangular.ArmMenger