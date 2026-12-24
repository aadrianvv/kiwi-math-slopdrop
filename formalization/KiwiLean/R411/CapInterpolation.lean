import KiwiLean.R411.CapWitness

/-! # The cap-sensitive remainder in the near region

In the interpolation polynomial the remainder coefficient is proportional
to the top derivative cap. Dividing the parameter r by the relative cap
retains that factor throughout the stationarity calculation.
-/

namespace KiwiLean.R411
open Central Set Real NearLarge
open Spline (D sigma)
open Polynomial (coeff_C_mul)

variable {n k m : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)}
    {t r v τ : ℝ} {F : ℝ → ℝ}

theorem tailScale_cap (z : Fin m → ℝ) (hv : 0 < v) (r : ℝ) :
    tailScale z (r/v) = v * tailScale z r := by
  rw [tailScale,tailScale,tailPoly,tailPoly,coeff_C_mul,coeff_C_mul,
    show -(1/(r/v)) = v * -(1/r) by rw [div_div_eq_mul_div]; ring,
    abs_mul (v * _) _,abs_mul v,abs_of_pos hv,abs_mul (-(1/r))]
  ring

theorem sectionJet_lip_cap (hk : k < n) (hv : 0 < v) (hq : Q u = normalizedQ n k)
    (hτ : τ ≤ v*sigma n) (hf : JetClass n τ 0 2 F)
    (x : ℝ) (hx : x ∈ Icc 0 (2*scale n k)) (y : ℝ) (hy : y ∈ Icc 0 (2*scale n k)) :
    |iteratedDeriv (n-k-1) (sectionJet n k F 0) x -
      iteratedDeriv (n-k-1) (sectionJet n k F 0) y| ≤
      tailScale u (((n-k:ℕ):ℝ)/v) * |x-y| := by
  have hb := scale_pos hk
  have hn : 0 < n := by omega
  have hd : 0 < D n k := by unfold D; positivity
  have hm (x : ℝ) (hx : x ∈ Icc 0 (2*scale n k)) : 0+x/scale n k ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith [div_nonneg hx.1 hb.le],by linarith [(div_le_iff₀ hb).mpr hx.2]⟩
  have he := (hf.mono hτ).2.2 _ (hm x hx) _ (hm y hy)
  rw [add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_pos hb] at he
  rw [sectionJet_top hk hf.1,sectionJet_top hk hf.1,←sub_div,←mul_sub,abs_div,abs_mul,
    abs_of_pos hd,abs_of_pos (by positivity : 0 < ((scale n k)⁻¹)^(n-k-1)),
    tailScale_cap u hv,tailScale_grid hk hq]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) hd.le) (le_of_eq ?_)
  conv => rhs; rw [show n-k = n-k-1+1 by omega,pow_succ]
  rw [inv_pow]
  field_simp

theorem near_cap (hk : k+1 < n) (hr : 4 ≤ n-k) (hv : 0 < v) (grid : RootData n k u i)
    (inc : StrictMono u) (hq : Q u = normalizedQ n k)
    (hτ : τ ≤ v*sigma n) (hu : τ ≤ sigma n) (hf : JetClass n τ 0 2 F)
    (ht : 0 < t) (ht' : t < u i) (hs : HasDerivAt (sectionJet n k F 0) 0 t) :
    |sectionJet n k F 0 t| ≤ 2/(2*(k:ℝ)+1) + v/(((n-k:ℕ):ℝ)*beta n k) := by
  let Y := sectionJet n k F 0
  have hn : 0 < n := by omega
  have hk' : k < n := by omega
  have hb := scale_pos hk'
  have hnode := sectionJet_nodes (c := 0) hk' (nodal_comparison hk') (hf.mono hu) le_rfl (by norm_num)
  have nodes (j) : |Y (u j)| ≤ |normalizedV n k (u j)| :=
    hnode.2 _ ⟨(grid.pos j).le,grid.upper j⟩ (by rw [←hq,node_Q_zero grid.pos])
  obtain ⟨w,hw,he⟩ := node_ratio nodes
  have hr' : 0 < n-k := by omega
  have data : BaseData u (scale n k) (((n-k:ℕ):ℝ)/v)
      (mainPoly u k (scale n k) (Y 0) w) Y := by
    refine ⟨grid.pos,grid.upper,inc.injective,by positivity,sectionJet_smooth hk' hf.1 0,?_,
      sectionJet_lip_cap hk' hv hq hτ hf,mainPoly_degree ..,?_,?_⟩
    · rw [tailScale_cap _ hv,tailScale_grid hk' hq]
      unfold sigma D
      positivity
    · simp [mainPoly_eval]
    · intro j
      rw [mainPoly_node hk' grid.pos hq]
      exact he j
  have hi (j) : u i ≤ u j := by
    rcases eq_or_ne j i with rfl|hj
    · exact le_rfl
    exact (grid.first j hj).le
  obtain ⟨H⟩ := data.near hw i hi grid.mean ht ht'
  have interp := (nodal_interpolation hk grid inc hq (sectionJet_smooth hk' hf.1 0)
    (sectionJet_lip hk' (hf.mono hu) le_rfl (by norm_num)) nodes).1 t ht ht'
  have D : Nodes.NearData n k u i Y t :=
    ⟨ht,ht',hi,grid.upper,grid.mean,grid.equation 0,hs,interp⟩
  have q := H.near_bound i hi grid.mean (by omega) (by positivity) (by positivity)
    (le_refl 0) ht.le ht D.before_mean (fun j => ht'.trans_le (hi j)) grid.upper hs
  rw [D.reciprocal,mul_zero,Real.exp_zero,mul_one,add_zero,sub_zero,div_self hb.ne',
    mul_zero,Real.exp_zero,one_mul,div_mul_eq_mul_div,div_div_eq_mul_div,one_mul] at q
  exact q.trans (add_le_add le_rfl (min_le_left _ _))

#print axioms near_cap
end KiwiLean.R411
