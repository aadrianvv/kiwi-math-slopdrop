import KiwiLean.R404.Dec25CorridorCofinalRails
import KiwiLean.R404.Dec25CorridorSeamBudget

/-! A rail displaced by three gluing radii is strictly away from every one
of finitely many old wall levels, including old levels *equal* in the limit
to the original unshifted wall. Uniform in microscopic moving roundoff. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Real
open KiwiLean.R404.GPSRoom
open scoped Topology

def latchSlope (z:ℝ)(forward:Bool)(m:ℕ):ℝ:=
  if forward then z+3/(m:ℝ) else z-3/(m:ℝ)

theorem latch_slope_clear {I:Type*}[Finite I] (v:I→ℝ)(z:ℝ)(pos:Bool):
    ∀ᶠ m:ℕ in atTop,∀i,1/(m:ℝ)^9+1/(m:ℝ)< |latchSlope z pos m-v i|:=by
  have inv:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have W:Tendsto (fun m:ℕ=>1/(m:ℝ)^9+1/(m:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,inv_pow,zero_pow (by decide : (9:ℕ)≠0),zero_add] using (inv.pow 9).add inv
  have V:Tendsto (fun m:ℕ=>3/(m:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul (3:ℝ)
  have L:Tendsto (latchSlope z pos) atTop (𝓝 z):=by
    cases pos
    · change Tendsto (fun m:ℕ=>z-3/(m:ℝ)) atTop (𝓝 z)
      simpa only [sub_zero] using tendsto_const_nhds.sub V
    · change Tendsto (fun m:ℕ=>z+3/(m:ℝ)) atTop (𝓝 z)
      simpa only [add_zero] using tendsto_const_nhds.add V
  apply Filter.eventually_all.mpr
  intro i
  by_cases eq:v i=z
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m mp
    have one:(1:ℝ)≤m:=by exact_mod_cast mp
    have M:0<(m:ℝ):=by linarith
    have pw:(m:ℝ)≤(m:ℝ)^9:=by
      calc (m:ℝ)=1*m:=by ring
           _≤(m:ℝ)^8*m:= mul_le_mul_of_nonneg_right (one_le_pow₀ one) M.le
           _=(m:ℝ)^9:=by ring
    have b:1/(m:ℝ)^9≤1/m:=one_div_le_one_div_of_le M pw
    have h:1/(m:ℝ)+1/m<3/m:=by rw [←add_div]; exact div_lt_div_of_pos_right (by norm_num) M
    have val:|latchSlope z pos m-z|=3/(m:ℝ):=by
      cases pos <;> simp [latchSlope,abs_of_nonneg (show 0≤3/(m:ℝ) by positivity)]
    rw [eq,val]
    linarith
  · exact W.eventually_lt ((L.sub_const (v i)).abs) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq)))

def displacedLevel (c:ℤ)(forward:Bool)(s:ℕ):ℤ:=
  if forward then c+s+1 else c-s

theorem displaced_clear {I:Type*}[Fintype I](R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (x:ℕ→I→ℤ)(v:I→ℝ)(levels:∀i,Tendsto (fun n=>(x n i:ℝ)/R n) atTop (𝓝 (v i)))
    (c:ℕ→ℤ)(z:ℝ)(cg:Tendsto (fun n=>(c n:ℝ)/R n) atTop (𝓝 z))(forward:Bool):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      let r:=cellsAt (R n) (1/(m:ℝ)^9)
      let h:=cellsAt (R n) (1/(m:ℝ))
      offLevels (Finset.univ.image (x n)) (displacedLevel (c n) forward (3*(h+1))) (r+(h+1)+2):=by
  filter_upwards [latch_slope_clear v z forward] with m clear
  let r:=fun n=>cellsAt (R n) (1/(m:ℝ)^9)
  let h:=fun n=>cellsAt (R n) (1/(m:ℝ))
  have rr:=cellsAt_scaled R rp inf (p:=(1/(m:ℝ)^9)) (by positivity)
  have hh:=cellsAt_scaled R rp inf (p:=(1/(m:ℝ))) (by positivity)
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp inf
  have one:Tendsto (fun n=>(1:ℝ)/R n) atTop (𝓝 0):=by simpa only [one_div] using inv
  have two:Tendsto (fun n=>(2:ℝ)/R n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul (2:ℝ)
  have sh:Tendsto (fun n=>((3*(h n+1):ℕ):ℝ)/R n) atTop (𝓝 (3/(m:ℝ))):=by
    convert (hh.add one).const_mul 3 using 1
    · funext n
      simp only [←add_div,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←mul_div_assoc,h]
    · simp [div_eq_mul_inv]
  apply off_levels_cofinally R rp x v levels _ (latchSlope z forward m) _ _ _ _ clear
  · cases forward
    · simpa only [displacedLevel,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast,sub_div,
        latchSlope] using cg.sub sh
    · simpa only [displacedLevel,ite_true,Int.cast_add,Int.cast_one,Int.cast_natCast,add_div,
        add_zero,latchSlope] using (cg.add sh).add one
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_div,add_zero,r,h] using
      (rr.add (hh.add one)).add two
#print axioms latch_slope_clear
#print axioms displaced_clear
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


