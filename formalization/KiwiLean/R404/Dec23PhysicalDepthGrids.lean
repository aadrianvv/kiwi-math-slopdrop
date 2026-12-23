import KiwiLean.R404.Dec23DyadicDepthRounding
/-! Genuine finite grids for every bulk depth and larger collar depth,
including zero depth at the original wall. Only a nonempty grid needs
a path-geometric check. All remainders are absorbed by absolute constants. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Real

def depthTarget (n:ℕ):ℕ:=max 3 ((n+1)/8)

structure DepthGrids (d h:ℕ) where
  N:ℕ
  M:ℕ
  localBound:geomGrid 3 N≤depthTarget d
  outerBound:geomGrid (geomGrid 3 N) M≤depthTarget h
  coverLocal:d+1≤16*geomGrid 3 N
  coverOuter:h+1≤16*geomGrid (geomGrid 3 N) M
  nonzeroLocal:0<N→8*geomGrid 3 N≤d+1
  nonzeroOuter:0<M→8*geomGrid (geomGrid 3 N) M≤h+1

theorem depth_grids_exist {d h:ℕ}(dh:d≤h):Nonempty (DepthGrids d h):=by
  obtain ⟨N,na,an⟩:=dyadic_depth (a:=3) (by decide) (show 3≤depthTarget d from le_max_left _ _)
  let a:=geomGrid 3 N
  have a3:3≤a:=(show geomGrid 3 0≤geomGrid 3 N from (geomGrid_strict (by decide:0<3)).monotone (Nat.zero_le _))
  have tar:depthTarget d≤depthTarget h:=max_le_max_left _ (Nat.div_le_div_right (by omega))
  obtain ⟨M,ma,am⟩:=dyadic_depth (a:=a) (by omega) (na.trans tar)
  let b:=geomGrid a M
  have nstep:0<N→3<a:=fun hn=>(show geomGrid 3 0<geomGrid 3 N from (geomGrid_strict (by decide:0<3)) hn)
  have mstep:0<M→3<b:=by
    intro hm
    apply a3.trans_lt
    simpa only [geomGrid,pow_zero,mul_one,b] using (geomGrid_strict (by omega:0<a) (show 0<M from hm))
  change depthTarget d<2*a at an
  change depthTarget h<2*b at am
  change a≤depthTarget d at na
  change b≤depthTarget h at ma
  unfold depthTarget at an am na ma
  refine ⟨⟨N,M,na,ma,?_,?_,?_,?_⟩⟩
  · change d+1≤16*a;omega
  · change h+1≤16*b;omega
  · intro hn;change 8*a≤d+1;have p:=nstep hn;omega
  · intro hm;change 8*b≤h+1;have p:=mstep hm;omega

theorem grid_with_factor {a R n C:ℕ}{e:ℝ}(e0:0≤e) (R0:0<R)
    (room:R≤C*geomGrid a n):(((2:ℝ)^e)⁻¹)^n≤(((C:ℝ)*a)/(R:ℝ))^e:=by
  have rp:0<(R:ℝ):=by exact_mod_cast R0
  have ge:(R:ℝ)≤(C:ℝ)*((a:ℝ)*2^n):=by exact_mod_cast room
  have ratio:1/(2:ℝ)^n≤((C:ℝ)*a)/(R:ℝ):=by
    apply (div_le_div_iff₀ (by positivity) rp).mpr
    linarith only [ge]
  have powers:((2:ℝ)^n)^e=((2:ℝ)^e)^n:=by
    rw [←Real.rpow_natCast 2 n,←Real.rpow_mul (by norm_num:(0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num:(0:ℝ)≤2),Real.rpow_natCast]
  calc _=(1/(2:ℝ)^n)^e:=by rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,powers,one_div,inv_pow]
       _≤_:=Real.rpow_le_rpow (by positivity) ratio e0

theorem DepthGrids.price {d h:ℕ}(G:DepthGrids d h){e g:ℝ}(e0:0≤e) (g0:0≤g):
    ((((2:ℝ)^e)⁻¹)^G.N)*((((2:ℝ)^g)⁻¹)^G.M)≤
       ((48:ℝ)^e*48^g)*((1+(d:ℝ))^(-(e-g))*(1+(h:ℝ))^(-g)):=by
  let D:ℝ:=1+(d:ℝ)
  let H:ℝ:=1+(h:ℝ)
  have dp:0<D:=by dsimp only [D];positivity
  have hp:0<H:=by dsimp only [H];positivity
  have l:=grid_with_factor e0 (Nat.succ_pos d) G.coverLocal
  have o:=grid_with_factor g0 (Nat.succ_pos h) G.coverOuter
  have a:geomGrid 3 G.N≤3*(d+1):=by have cap:=G.localBound;unfold depthTarget at cap;omega
  have left:(((2:ℝ)^e)⁻¹)^G.N≤(48/D)^e:=by
    convert l using 2; dsimp only [D]; push_cast; ring
  have right:(((2:ℝ)^g)⁻¹)^G.M≤(48*(D/H))^g:=by
    apply o.trans (Real.rpow_le_rpow (by positivity) ?_ g0)
    have ar:((geomGrid 3 G.N:ℕ):ℝ)≤3*D:=by
      have c:((geomGrid 3 G.N:ℕ):ℝ)≤3*((d:ℝ)+1):=by exact_mod_cast a
      dsimp only [D];linarith only [c]
    change (16:ℝ)*((geomGrid 3 G.N:ℕ):ℝ)/((h+1:ℕ):ℝ)≤48*(D/H)
    rw [show ((h+1:ℕ):ℝ)=H by dsimp only [H];push_cast;ring,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [ar]) hp.le
  apply (mul_le_mul left right (by positivity) (Real.rpow_nonneg (by positivity) _)).trans_eq
  rw [Real.div_rpow (by norm_num:0≤(48:ℝ)) dp.le,Real.mul_rpow (by norm_num:0≤(48:ℝ)) (div_nonneg dp.le hp.le)]
  calc _=(48^e*48^g)*(D^(-e)*(D/H)^g):=by rw [Real.rpow_neg dp.le];ring
       _=_:=by rw [mul_depth_exponents dp hp]

#print axioms depth_grids_exist
#print axioms DepthGrids.price
end KiwiLean.R404.Triangular.ArmMenger