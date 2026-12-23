import KiwiLean.R404.Dec23LocalWallArmPrice
/-! Raw power estimates at strictly smaller ordinary (unrounded) annuli
imply the exact run-power potentials with a universal endpoint factor.
No condition beyond the largest finite radius of the actual grid is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal ArmScaleCost
open scoped ENNReal Classical BigOperators

def geomGrid (a j:ℕ):ℕ:=a*2^j

theorem geomGrid_strict {a:ℕ}(a0:0<a):StrictMono (geomGrid a):=by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold geomGrid
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide:(1:ℕ)<2) (Nat.lt_succ_self _)) a0

def simpleRun (H:ℕ→ℕ→Set Config)(a i t:ℕ) : Set Config :=
  if i=t then univ else H (geomGrid a i) (geomGrid a t-1)

theorem raw_power_to_grid {p:Icc (0:ℝ) 1}(H:ℕ→ℕ→Set Config){K e:ℝ}(K1:1≤K)(e0:0≤e)
    (a N:ℕ)(a2:2≤a)
    (raw:∀s t:ℕ,2≤s→s≤t→t<geomGrid a N→(siteLaw p).real (H s t)≤K*((s:ℝ)/t)^e):
    RunPower p N (simpleRun H a) (K*(2:ℝ)^e) (((2:ℝ)^e)⁻¹):=by
  intro i t it tN
  have K0:=zero_le_one.trans K1
  by_cases eq:i=t
  · subst t
    simp only [simpleRun,ite_eq_left rfl,probReal_univ,Nat.sub_self,pow_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num:(1:ℝ)≤2) e0)
  rw [simpleRun,ite_eq_right eq]
  let R:=geomGrid a
  let m:=t-i
  let u:=R t-1
  have boost:=geomGrid_strict (by omega:0<a)
  have base:2≤R i:=a2.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have ineq:R i≤u:=by have g:R i<R t:=boost (lt_of_le_of_ne it eq);dsimp only [u];omega
  have top:u<geomGrid a N:=by
    have le:R t≤R N:=boost.monotone tN
    change u<R N
    dsimp only [u];omega
  have equiv:R i*2^m=R t:=by
    change (a*2^i)*2^(t-i)=a*2^t
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le it]
  have size:R i*2^m≤2*u:=by rw [equiv];dsimp only [u];omega
  have u0:0<(u:ℝ):=by exact_mod_cast (show 0<u by omega)
  have ratio:(R i:ℝ)/u≤2/(2:ℝ)^m:=by
    apply (div_le_div_iff₀ u0 (by positivity)).mpr
    exact_mod_cast size
  have powers:((2:ℝ)^m)^e=((2:ℝ)^e)^m:=by
    rw [←Real.rpow_natCast 2 m,←Real.rpow_mul (by norm_num:(0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num:(0:ℝ)≤2),Real.rpow_natCast]
  apply (raw (R i) u base ineq top).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ratio e0) K0).trans_eq
  change K*(2/(2:ℝ)^m)^e=K*(2:ℝ)^e*(((2:ℝ)^e)⁻¹)^m
  rw [Real.div_rpow (by norm_num:(0:ℝ)≤2) (by positivity),powers,div_eq_mul_inv,inv_pow]
  ring

theorem raw_phase_to_grid {p:Icc (0:ℝ) 1}(k:ℕ)(x:Site){K e:ℝ}(K1:1≤K)(e0:0≤e)
    (a N:ℕ)(a2:2≤a)
    (raw:∀s t:ℕ,2≤s→s≤t→t<geomGrid a N→phaseCost p k x s t≤K*((s:ℝ)/t)^e):
    RunPower p N (phaseRun k x (geomGrid a)) (K*(2:ℝ)^e) (((2:ℝ)^e)⁻¹):=
  raw_power_to_grid (phaseEvent k x) K1 e0 a N a2 raw

theorem raw_three_to_grid {p:Icc (0:ℝ) 1}(x:Site){K e:ℝ}(K1:1≤K)(e0:0≤e)
    (a N:ℕ)(a2:2≤a)
    (raw:∀s t:ℕ,2≤s→s≤t→t<geomGrid a N→(siteLaw p).real {w|ThreeAnnulus w x s t}≤K*((s:ℝ)/t)^e):
    RunPower p N (threeRun x (geomGrid a)) (K*(2:ℝ)^e) (((2:ℝ)^e)⁻¹):=
  raw_power_to_grid (fun s t=>{w|ThreeAnnulus w x s t}) K1 e0 a N a2 raw

#print axioms raw_phase_to_grid
#print axioms raw_three_to_grid
end KiwiLean.R404.Triangular.ArmMenger