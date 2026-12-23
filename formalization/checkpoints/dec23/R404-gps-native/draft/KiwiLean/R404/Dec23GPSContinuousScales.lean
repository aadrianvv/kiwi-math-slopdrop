import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Scale bookkeeping for a real, not integral, hydrodynamic mesh.
All facts are unconditional analysis of the actual floor-log-two
radii. In particular there is no all-mesh assertion about the
near-critical clock or any supposition that εR is an integer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.GPSScale

def alpha:ℝ:=2^(5/4:ℝ)
def beta:ℝ:=2^(3/4:ℝ)

theorem choices : 1≤alpha ∧ alpha<4 ∧ beta=4/alpha ∧ 1<beta := by
  have a : (1:ℝ)<2^(5/4:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have f : (2:ℝ)^(5/4:ℝ)<2^(2:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨a.le,by norm_num [alpha] at f ⊢;exact f,?_,Real.one_lt_rpow (by norm_num) (by norm_num)⟩
  apply (eq_div_iff (Real.rpow_pos_of_pos (by norm_num) _).ne').mpr
  change (2:ℝ)^(3/4:ℝ)*2^(5/4:ℝ)=4
  rw [←Real.rpow_add (by norm_num)];norm_num

theorem dyadic_rpow (e : ℝ) (n : ℕ) : ((2:ℝ)^e)^n=((2:ℕ)^n:ℝ)^e := by
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  norm_cast

theorem bin (n : ℕ) (nz : 1≤n) :
    2^Nat.log 2 n≤n ∧ n<2*2^Nat.log 2 n := by
  refine ⟨Nat.pow_log_le_self _ (by omega),?_⟩
  have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rwa [pow_succ,mul_comm] at h

theorem floor_bin {c R : ℝ} (_cp : 0<c) (big : 2≤c*R) :
    let j := Nat.log 2 ⌊c*R⌋₊
    c*R/4≤((2:ℕ)^j:ℝ) ∧ ((2:ℕ)^j:ℝ)≤c*R := by
  intro j
  let k := ⌊c*R⌋₊
  have kp : 1≤k := Nat.le_floor (by norm_num;linarith only [big])
  obtain ⟨lo,hi⟩:= bin k kp
  have u : (k:ℝ)≤c*R := Nat.floor_le (by linarith only [big])
  have v : c*R<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have nk : k+1≤2*2^j :=hi
  have K : (k:ℝ)+1 ≤ 2*((2:ℕ)^j:ℝ) := by exact_mod_cast nk
  have pos : 0<((2:ℕ)^j:ℝ) := by positivity
  refine ⟨?_,(show ((2:ℕ)^j:ℝ)≤(k:ℝ) by exact_mod_cast lo).trans u⟩
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  refine v.le.trans (K.trans ?_)
  exact (show ∀z:ℝ,0≤z→2*z≤z*4 from fun z hz=>by linarith) _ pos.le

theorem normalized_scales {c e R : ℝ} (cp : 0<c) (ep : 0<e) (rp : 0<R) (coarse : 2≤c*R)
    {k : ℕ} (kp : 1≤k) (ks : (k:ℝ)≤e*R) (tiny : e≤c/32) :
    let j:=Nat.log 2 ⌊c*R⌋₊
    let K:=Nat.log 2 k
    k<2^(K+1) ∧ 4*k<2^j ∧ K≤j ∧
    R^(5/4:ℝ)/alpha^j≤(4/c)^(5/4:ℝ) ∧ beta^j≤c^(3/4:ℝ)*R^(3/4:ℝ) ∧
    beta^(K+1)≤(2*e)^(3/4:ℝ)*R^(3/4:ℝ) := by
  intro j K
  obtain ⟨a,b⟩:=floor_bin cp coarse
  change c*R/4≤((2:ℕ)^j:ℝ) at a
  change ((2:ℕ)^j:ℝ)≤c*R at b
  have ab : 4*(k:ℝ)<((2:ℕ)^j:ℝ) := by
    calc 4*(k:ℝ)≤4*(e*R) := mul_le_mul_of_nonneg_left ks (by norm_num)
         _ ≤4*((c/32)*R):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tiny rp.le) (by norm_num)
         _ = c*R/8 := by ring
         _ < c*R/4 := (show ∀v:ℝ,0<v→v/8<v/4 from fun v h=>by linarith) _ (mul_pos cp rp)
         _ ≤ _ := a
  have lt : 4*k<2^j := by exact_mod_cast ab
  obtain ⟨h0,h1⟩:=bin k kp
  change 2^K≤k at h0
  change k<2*2^K at h1
  have le : K≤j := by
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0<2) h.le
    change 2^j≤2^K at H;omega
  have ds : R/((2:ℕ)^j:ℝ)≤4/c := by
    rw [div_le_div_iff₀ (by positivity) cp]
    have h:=(div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp a
    simpa only [mul_comm] using h
  refine ⟨by simpa only [pow_succ,mul_comm] using h1,lt,le,?_,?_,?_⟩
  · rw [alpha,dyadic_rpow,←Real.div_rpow rp.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ds (by norm_num)
  · rw [beta,dyadic_rpow,←Real.mul_rpow cp.le rp.le]
    exact Real.rpow_le_rpow (by positivity) b (by norm_num)
  · rw [beta,dyadic_rpow,←Real.mul_rpow (by positivity : 0≤2*e) rp.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have Y : ((2:ℕ)^K:ℝ)≤(k:ℝ) := by exact_mod_cast h0
    push_cast
    rw [pow_succ]
    norm_num only [Nat.cast_ofNat] at Y
    nlinarith only [Y,ks]

theorem small_constant {A b m : ℝ} (bp : 0<b) (mp : 0<m) :
    ∃ c:ℝ,0<c ∧ c<m ∧ A*c^(3/4:ℝ)<b := by
  have cv : Tendsto (fun z:ℝ => A*z^(3/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun z:ℝ=>A*z^(3/4:ℝ)) 0 := by fun_prop (disch:=norm_num)
    have t:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using t
  have e := (cv.eventually (eventually_lt_nhds bp)).and (((eventually_lt_nhds mp).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨c,price,up,pos⟩:=e.exists
  exact ⟨c,pos,up,price⟩

#print axioms normalized_scales
#print axioms small_constant
end KiwiLean.R404.GPSScale
