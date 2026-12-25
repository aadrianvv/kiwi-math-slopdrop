import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! A choice of the two seam resolutions made *before* the fine mesh.
The row has O(m^9) centers; width m^-9 and gluing radius m^-1 make
the total four-arm price O(m^-1) and the finite corner price o(1).
Integer rounding is retained throughout. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Real
open scoped Topology

def cellsAt (R p:ℝ):ℕ:=⌊R*p⌋₊

theorem cellsAt_scaled (R:ℕ→ℝ)(rp:∀i,0<R i)(large:Tendsto R atTop atTop)
    {p:ℝ}(p0:0≤p): Tendsto (fun n=>(cellsAt (R n) p:ℝ)/R n) atTop (𝓝 p) := by
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp large
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n=>p-(R n)⁻¹) atTop (𝓝 p) by simpa using tendsto_const_nhds.sub inv)
    tendsto_const_nhds
  · intro n
    apply (le_div_iff₀ (rp n)).mpr
    rw [sub_mul,inv_mul_cancel₀ (rp n).ne']
    dsimp only [cellsAt]
    linarith only [Nat.lt_floor_add_one (R n*p),mul_comm p (R n)]
  · intro n
    exact (div_le_iff₀ (rp n)).mpr (by simpa only [cellsAt,mul_comm p (R n)] using Nat.floor_le (mul_nonneg (rp n).le p0))

def seamCost (R s t b:ℝ)(N Y:ℕ)(K C ξ:ℝ):ℝ :=
  (2*N:ℕ)*(K*((((cellsAt R s+2:ℕ):ℝ))/cellsAt R t)^(5/4:ℝ)) +
  (2*Y:ℕ)*(C*((((cellsAt R s+(cellsAt R t+1):ℕ):ℝ))/cellsAt R b)^ξ)

theorem seamCost_limit (R:ℕ→ℝ)(rp:∀i,0<R i)(large:Tendsto R atTop atTop)
    {s t b:ℝ}(sp:0<s)(tp:0<t)(bp:0<b)(N Y:ℕ)(K C ξ:ℝ):
    Tendsto (fun n=>seamCost (R n) s t b N Y K C ξ) atTop
      (𝓝 ((2*N:ℕ)*(K*(s/t)^(5/4:ℝ))+(2*Y:ℕ)*(C*((s+t)/b)^ξ))) := by
  have S:=cellsAt_scaled R rp large sp.le
  have T:=cellsAt_scaled R rp large tp.le
  have B:=cellsAt_scaled R rp large bp.le
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp large
  have Z (k:ℝ):Tendsto (fun n=>k/R n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul k
  have A:Tendsto (fun n=>(((cellsAt (R n) s+2:ℕ):ℝ))/(cellsAt (R n) t)) atTop (𝓝 (s/t)):=by
    convert (S.add (Z 2)).div T tp.ne' using 1
    · funext n
      simp only [Pi.div_apply,Nat.cast_add,Nat.cast_ofNat,←add_div,div_div_div_cancel_right₀ (rp n).ne']
    · rw [add_zero]
  have F:Tendsto (fun n=>(((cellsAt (R n) s+(cellsAt (R n) t+1):ℕ):ℝ))/(cellsAt (R n) b))
      atTop (𝓝 ((s+t)/b)):=by
    convert (S.add (T.add (Z 1))).div B bp.ne' using 1
    · funext n
      simp only [Pi.div_apply,Nat.cast_add,Nat.cast_one,←add_div,div_div_div_cancel_right₀ (rp n).ne']
    · rw [add_zero]
  exact ((A.rpow_const (p:=(5/4:ℝ)) (Or.inl (div_pos sp tp).ne')).const_mul K |>.const_mul ((2*N:ℕ):ℝ)).add
    ((F.rpow_const (p:=ξ) (Or.inl (div_pos (add_pos sp tp) bp).ne')).const_mul C |>.const_mul ((2*Y:ℕ):ℝ))

theorem choose_seam_mesh (R:ℕ→ℝ)(rp:∀i,0<R i)(large:Tendsto R atTop atTop)
    (A Y:ℕ)(K C:ℝ){b ξ:ℝ}(bp:0<b)(xp:0<ξ){ε:ℝ}(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀ᶠ i:ℕ in atTop,
     seamCost (R i) (1/(m:ℝ)^9) (1/(m:ℝ)) b (A*m^9) Y K C ξ < ε := by
  have inv:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi:Tendsto (fun m:ℕ=>1/(m:ℝ)^9+1/(m:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,inv_pow,zero_pow (by decide : (9:ℕ)≠0),zero_add] using (inv.pow 9).add inv
  have lim:Tendsto (fun m:ℕ=>2*(A:ℝ)*K*(m:ℝ)⁻¹+(2*Y:ℕ)*(C*((1/(m:ℝ)^9+1/(m:ℝ))/b)^ξ))
      atTop (𝓝 0) := by
    simpa only [zero_div,Real.zero_rpow xp.ne',mul_zero,add_zero] using
      (inv.const_mul (2*(A:ℝ)*K)).add ((((hi.div_const b).rpow_const (Or.inr xp.le)).const_mul C).const_mul ((2*Y:ℕ):ℝ))
  filter_upwards [lim.eventually_lt_const ep,eventually_gt_atTop (0:ℕ)] with m small mp
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  have eq:(1/(m:ℝ)^9)/(1/m) = 1/(m:ℝ)^8 := by field_simp
  have pw : ((m:ℝ)^8)^(5/4:ℝ)=(m:ℝ)^10 := by
    rw [←Real.rpow_natCast_mul pos.le,show ((8:ℕ):ℝ)*(5/4:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have id:(2*(A*m^9):ℕ)*(K*((1/(m:ℝ)^9)/(1/m))^(5/4:ℝ)) = 2*(A:ℝ)*K*(m:ℝ)⁻¹:=by
    rw [eq,Real.div_rpow (by norm_num) (pow_nonneg pos.le _),Real.one_rpow,pw]
    push_cast
    field_simp
  apply (seamCost_limit R rp large (one_div_pos.mpr (pow_pos pos _)) (one_div_pos.mpr pos)
    bp (A*m^9) Y K C ξ).eventually_lt_const
  simpa only [id] using small

#print axioms choose_seam_mesh
end KiwiLean.R404.GPSRoom
end


