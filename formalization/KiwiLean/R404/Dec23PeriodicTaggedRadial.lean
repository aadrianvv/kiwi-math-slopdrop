import KiwiLean.R404.Dec23AnchoredBulkSummation
/-! An actual lattice-point sum of 4-arm pivotal and tagged one-arm
prices. Close to the nearest marked point BOTH have radius d rather
than R. The entire loss is integrable (5/4+5/48=65/48<2): no annular
quasi-multiplicativity is needed in the many-point Russo estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset Real ArmMenger
open scoped BigOperators Classical

theorem single_tag_sum (A:Finset Site)(c:Site){R:ℕ}(Rp:0<R)(inside:(A:Set Site)⊆boxAround c R)
    {C:ℝ}(C0:0≤C)(k:ℕ)(f:Site→ℝ)
    (bound:∀x∈A,f x≤(C*(R:ℝ)^(-((k:ℝ)*(5/48:ℝ))))*(shellDistance c x^(-(5/4:ℝ))*shellDistance c x^(-(5/48:ℝ)))):
    (∑x∈A,f x)≤(C*radialBudget (65/48))*(R:ℝ)^(3/4-((k:ℝ)+1)*(5/48):ℝ):=by
  let V:=C*(R:ℝ)^(-((k:ℝ)*(5/48:ℝ)))
  have V0:0≤V:=mul_nonneg C0 (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  have rp:0<(R:ℝ):=by exact_mod_cast Rp
  have P:=radial_weight_sum A c Rp inside (e:=65/48) (by norm_num) (by norm_num)
  calc _≤∑x∈A,V*shellDistance c x^(-(65/48:ℝ)):=by
         apply sum_le_sum
         intro x hx
         have d:0<shellDistance c x:=by unfold shellDistance;positivity
         have eq:shellDistance c x^(-(5/4:ℝ))*shellDistance c x^(-(5/48:ℝ))=shellDistance c x^(-(65/48:ℝ)):=by
           rw [←Real.rpow_add d];norm_num
         simpa only [V,eq] using bound x hx
       _=V*(∑x∈A,shellDistance c x^(-(65/48:ℝ))):=(Finset.mul_sum _ _ _).symm
       _≤_:=mul_le_mul_of_nonneg_left P V0
       _=_:=by
         have add:(R:ℝ)^(-((k:ℝ)*(5/48:ℝ)))*(R:ℝ)^(2-65/48:ℝ)=(R:ℝ)^(3/4-((k:ℝ)+1)*(5/48):ℝ):=by
           rw [←Real.rpow_add rp];congr 1;ring
         dsimp only [V]
         rw [←add];ring

theorem far_tag_sum {α:Type*}(A:Finset α){R:ℕ}(Rp:0<R){C M:ℝ}(C0:0≤C)
    (area:(A.card:ℝ)≤M*(R:ℝ)^2)(k:ℕ)(f:α→ℝ)
    (bound:∀x∈A,f x≤C*((R:ℝ)^(-(5/4:ℝ))*(R:ℝ)^(-((k:ℝ)+1)*(5/48:ℝ)))):
    (∑x∈A,f x)≤(M*C)*(R:ℝ)^(3/4-((k:ℝ)+1)*(5/48):ℝ):=by
  have rp:0<(R:ℝ):=by exact_mod_cast Rp
  let V:=C*((R:ℝ)^(-(5/4:ℝ))*(R:ℝ)^(-((k:ℝ)+1)*(5/48:ℝ)))
  have v0:0≤V:=mul_nonneg C0 (mul_nonneg (Real.rpow_nonneg rp.le _) (Real.rpow_nonneg rp.le _))
  have p:(R:ℝ)^2*((R:ℝ)^(-(5/4:ℝ))*(R:ℝ)^(-((k:ℝ)+1)*(5/48:ℝ)))=(R:ℝ)^(3/4-((k:ℝ)+1)*(5/48):ℝ):=by
    rw [←Real.rpow_two,←Real.rpow_add rp,←Real.rpow_add rp];congr 1;ring
  calc _≤∑_x∈A,V:=sum_le_sum bound
       _=(A.card:ℝ)*V:=by simp
       _≤(M*(R:ℝ)^2)*V:=mul_le_mul_of_nonneg_right area v0
       _=_:=by dsimp only [V];rw [←p];ring

#print axioms single_tag_sum
#print axioms far_tag_sum
end KiwiLean.R404.Triangular.PeriodicPlateau