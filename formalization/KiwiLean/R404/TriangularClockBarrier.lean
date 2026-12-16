import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A first-passage barrier with no monotonicity assumption

It suffices to control the upward derivative only while the profile
is strictly between its starting value and twice that value.
-/

namespace KiwiLean.R404.Triangular.Clock

open Set
noncomputable section

theorem doubling_barrier {F : ℝ → ℝ} {a b x L : ℝ}
    (diff : Differentiable ℝ F) (initial : F a ≤ x) (xp : 0 < x)
    (ab : a ≤ b) (lp : 0 ≤ L) (budget : (b-a)*L < x)
    (cost : ∀ t ∈ Ioo a b, F t ∈ Ioo x (2*x) → deriv F t ≤ L) :
    F b < 2*x := by
  by_contra! high
  have cmp := diff.continuous
  have up : IsCompact (Icc a b ∩ F ⁻¹' Ici (2*x)) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage cmp)
  obtain ⟨y,⟨⟨ay,yb⟩,fy⟩,first⟩ := up.exists_isLeast ⟨b,⟨ab,le_rfl⟩,high⟩
  have down : IsCompact (Icc a y ∩ F ⁻¹' Iic x) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage cmp)
  obtain ⟨z,⟨⟨az,zy⟩,fz⟩,last⟩ := down.exists_isGreatest ⟨a,⟨le_rfl,ay⟩,initial⟩
  change 2*x ≤ F y at fy
  change F z ≤ x at fz
  have zy' : z < y := zy.lt_of_ne (by rintro rfl; linarith only [fy,fz,xp])
  obtain ⟨t,⟨zt,ty⟩,slope⟩ :=
    exists_deriv_eq_slope F zy' cmp.continuousOn diff.differentiableOn
  have ta := az.trans_lt zt
  have tb := ty.trans_le yb
  have low : x < F t :=
    lt_of_not_ge (fun h => zt.not_ge (last ⟨⟨ta.le,ty.le⟩,h⟩))
  have hi : F t < 2*x :=
    lt_of_not_ge (fun h => ty.not_ge (first ⟨⟨ta.le,tb.le⟩,h⟩))
  have bound := cost t ⟨ta,tb⟩ ⟨low,hi⟩
  rw [eq_div_iff (sub_ne_zero.mpr zy'.ne')] at slope
  have sub : y-z ≤ b-a := sub_le_sub yb az
  have charge := mul_le_mul bound sub (sub_nonneg.mpr zy) lp
  linarith only [charge,slope,budget,fy,fz]

#print axioms doubling_barrier

end
end KiwiLean.R404.Triangular.Clock
