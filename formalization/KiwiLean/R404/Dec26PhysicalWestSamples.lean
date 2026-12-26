import KiwiLean.R404.Dec26WestPatch
import KiwiLean.R404.Dec26LocalWest

/-! Literal original adjacent sites at any real point in a positive
west interval. Their rescaled shared physical midpoint tends to that
point (not just to a nearby tile); its outside endpoint is actually in
the selected column at every sufficiently fine scale. -/
namespace KiwiLean.R404.Triangular.Drive.FlatTrace
open Set Filter ArcRead KiwiLean.R398.Arm
open scoped Topology
noncomputable section

def idx (n:ℕ)(t:ℝ):ℤ:=⌊t*n⌋
def westIn (n:ℕ)(t:ℝ):Site:=(-(n:ℤ),idx n t)
def westOut (n:ℕ)(t:ℝ):Site:=(-(n:ℤ)-1,idx n t)
def hexRay : ℂ:=⟨1/2,Real.sqrt 3/2⟩
def westMid (n:ℕ)(t:ℝ):ℂ:=(center (westIn n t)+center (westOut n t))/2
def westView (n:ℕ)(t:ℝ):ℂ:=-1-(1/2:ℂ)*(n:ℂ)⁻¹+hexRay*((idx n t/n:ℝ):ℂ)
def westPoint (t:ℝ):ℂ:=-1+hexRay*t

theorem site_formula (p:Site):center p=(p.1:ℂ)+hexRay*(p.2:ℂ):=by
  apply Complex.ext
  · change (p.1:ℝ)+(p.2:ℝ)/2=_
    simp [hexRay];ring
  change Real.sqrt 3*(p.2:ℝ)/2=_
  simp [hexRay];ring

theorem expanded_view {n:ℕ}(hn:0<n)(t:ℝ):
    (n:ℂ)*westView n t=westMid n t:=by
  have n0:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  unfold westView westMid
  simp only [site_formula,westIn,westOut,Int.cast_neg,Int.cast_sub,Int.cast_one,Int.cast_natCast,
    Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
  field_simp
  ring

theorem idx_limit (t:ℝ):Tendsto (fun n:ℕ=>(idx n t:ℝ)/n) atTop (𝓝 t):=by
  have l:Tendsto (fun n:ℕ=>t-(n:ℝ)⁻¹) atTop (𝓝 t):=by
    simpa only [Function.comp_apply,sub_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub t
  apply l.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n pos
    have np:0<(n:ℝ):=by exact_mod_cast pos
    rw [le_div_iff₀ np,sub_mul,inv_mul_cancel₀ np.ne']
    exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
  filter_upwards [eventually_gt_atTop 0] with n pos
  exact (div_le_iff₀ (by positivity:0<(n:ℝ))).mpr (Int.floor_le _)

theorem west_view_limit (t:ℝ):Tendsto (fun n=>westView n t) atTop (𝓝 (westPoint t)):=by
  have inv:Tendsto (fun n:ℕ=>(n:ℂ)⁻¹) atTop (𝓝 0):=by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
          Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop))
    rw [Complex.ofReal_zero] at h
    exact h.congr (fun n => by simp [Function.comp_apply])
  simpa only [westView,westPoint,mul_zero,sub_zero,Function.comp_apply] using
    ((inv.const_mul (1/2:ℂ)).const_sub (-1:ℂ)).add
      (((Complex.continuous_ofReal.tendsto t).comp (idx_limit t)).const_mul hexRay)

theorem west_real_site {t:ℝ}(low:-1≤t)(high:t≤1)(n:ℕ):
    westIn n t∈axialBox n ∧ westOut n t∉axialBox n ∧ adjacent (westIn n t) (westOut n t):=by
  have low':-(n:ℤ)≤ idx n t:=Int.le_floor.mpr (by
    simpa only [Int.cast_neg,Int.cast_natCast,neg_one_mul] using
      mul_le_mul_of_nonneg_right low (Nat.cast_nonneg n:0≤(n:ℝ)))
  have high':idx n t≤(n:ℤ):=by
    have s:t*n≤(n:ℝ):=by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right high (Nat.cast_nonneg n:0≤(n:ℝ))
    exact_mod_cast (Int.floor_le _).trans s
  refine ⟨⟨le_rfl,by dsimp [westIn];omega,low',high'⟩,?_,Or.inl ⟨?_,rfl⟩⟩
  · intro x
    have p:=x.1
    change -(n:ℤ)≤ -(n:ℤ)-1 at p
    omega
  change |-(n:ℤ)-1-(-(n:ℤ))|=1
  rw [show -(n:ℤ)-1-(-(n:ℤ)) = -1 by ring]
  norm_num

theorem west_selected_row {u t v:ℝ}(lo:u<t)(hi:t<v):
    ∀ᶠ n:ℕ in atTop,westOut n t∈westExterior n (idx n u+1) (idx n v):=by
  filter_upwards [(idx_limit u).eventually_lt (idx_limit t) lo,
    (idx_limit t).eventually_lt (idx_limit v) hi,eventually_gt_atTop (0:ℕ)] with n a b np
  have p:0<(n:ℝ):=by exact_mod_cast np
  have q:idx n u< idx n t:=by exact_mod_cast (div_lt_div_iff_of_pos_right p).mp a
  have s:idx n t< idx n v:=by exact_mod_cast (div_lt_div_iff_of_pos_right p).mp b
  exact ⟨rfl,show idx n u + 1 ≤ idx n t by omega,s.le⟩

#print axioms expanded_view
#print axioms west_view_limit
#print axioms west_real_site
#print axioms west_selected_row
end
end KiwiLean.R404.Triangular.Drive.FlatTrace
