import KiwiLean.R007.MiddleBias
import KiwiLean.R007.ShellGeometry

/-! A genuinely fixed early cap and a fixed-fraction terminal cap are
available at every sufficiently large physical side. No growth of the
endpoint extension factor in the horizon is necessary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set Filter KiwiLean.R007.Switch.Low.Middle
open scoped Topology

theorem fixed_physical_cut_window (j L d:ℕ)(Lp:2≤L)
    (logL:exp (j:ℝ)≤L)(log1:exp 1≤L)
    (large:L*(2*L)≤d) {M:ℝ}(mp:(d:ℝ)≤M):
    let Q:=d/(2*L)
    let B:=sqrt (2*(L:ℝ))
    0<L ∧ L≤Q ∧ 0<B ∧ Q+Q≤d ∧ 2*(Q:ℝ)≤M ∧
    sqrt (d:ℝ)≤B*sqrt ((Q+Q:ℕ):ℝ) ∧
    2*sqrt ((L+L:ℕ):ℝ)≤M ∧ 4≤M*sqrt ((Q+Q:ℕ):ℝ) ∧
    1≤log ((d:ℝ)+1) ∧
    ∀k:ℕ,L+L≤k→k≤Q+Q→j≤⌊endDepth (log ((d:ℝ)+1)) (log (k:ℝ))⌋₊:=by
  intro Q B
  have l0:0<L:=by omega
  have l2:0<2*L:=by omega
  have qL:L≤Q:=(Nat.le_div_iff_mul_le l2).mpr large
  have q0:0<Q:=l0.trans_le qL
  have hdiv:Q*(2*L)≤d:=Nat.div_mul_le_self d (2*L)
  have hspan:d<(Q+1)*(2*L):=(Nat.div_lt_iff_lt_mul l2).mp (Nat.lt_succ_self Q)
  have h2:Q+Q≤d:=by
    calc Q+Q=Q*2:=by omega
         _≤Q*(2*L):=Nat.mul_le_mul_left _ (by omega)
         _≤d:=hdiv
  have cover:d≤(2*L)*(Q+Q):=by
    apply hspan.le.trans
    have H:Q+1≤Q+Q:=by omega
    exact (Nat.mul_le_mul_right (2*L) H).trans_eq (Nat.mul_comm _ _)
  have qr:0<(Q:ℝ):=by exact_mod_cast q0
  have lr:0<(L:ℝ):=by exact_mod_cast l0
  have ld:L+L≤d:=(Nat.add_le_add qL qL).trans h2
  have dr:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have md:0<M:=dr.trans_le mp
  have coverR:sqrt (d:ℝ)≤B*sqrt ((Q+Q:ℕ):ℝ):=by
    dsimp[B]
    rw [←sqrt_mul (by positivity:0≤2*(L:ℝ))]
    apply sqrt_le_sqrt
    exact_mod_cast cover
  have kk:4≤((L+L:ℕ):ℝ):=by exact_mod_cast (show 4≤L+L by omega)
  have K0:0≤((L+L:ℕ):ℝ):=by positivity
  have big:2*sqrt ((L+L:ℕ):ℝ)≤M:=by
    have A:2*sqrt ((L+L:ℕ):ℝ)≤((L+L:ℕ):ℝ):=by
      apply (sq_le_sq₀ (by positivity) K0).mp
      rw [mul_pow,sq_sqrt K0]
      nlinarith only [mul_nonneg (sub_nonneg.mpr kk) K0]
    exact A.trans ((by exact_mod_cast ld : ((L+L:ℕ):ℝ)≤d).trans mp)
  have big':4≤M*sqrt ((Q+Q:ℕ):ℝ):=by
    have m4:4≤M:= (by exact_mod_cast (show 4≤d by omega): (4:ℝ)≤d).trans mp
    have r:1≤sqrt ((Q+Q:ℕ):ℝ):=by
      rw [←sqrt_one];exact sqrt_le_sqrt (by exact_mod_cast (show 1≤Q+Q by omega))
    exact m4.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left r md.le)
  have T1:1≤log ((d:ℝ)+1):=(le_log_iff_exp_le (by positivity)).mpr
    (log1.trans (by exact_mod_cast (show L≤d+1 by omega)))
  refine ⟨l0,qL,sqrt_pos.mpr (by positivity),h2,?_,coverR,big,big',T1,?_⟩
  · have H:((Q+Q:ℕ):ℝ)≤d:=by exact_mod_cast h2
    simpa only [Nat.cast_add,two_mul] using H.trans mp
  · intro k hk kh
    have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have t1:(j:ℝ)≤log (k:ℝ):=(le_log_iff_exp_le kp).mpr
      (logL.trans (by exact_mod_cast (show L≤k by omega)))
    have prod:(k:ℝ)*exp (j:ℝ)≤(d:ℝ)+1:=by
      have R:(k:ℕ)*L≤d:=by
        calc k*L≤(Q+Q)*L:=Nat.mul_le_mul_right _ kh
             _=Q*(2*L):=by ring
             _≤d:=hdiv
      exact (mul_le_mul_of_nonneg_left logL kp.le).trans
        ((by exact_mod_cast R : (k:ℝ)*(L:ℝ)≤d).trans (by linarith))
    have Z:=log_le_log (mul_pos kp (exp_pos _)) prod
    rw [log_mul kp.ne' (exp_pos _).ne',log_exp] at Z
    exact Nat.le_floor (le_min t1 (by linarith))

theorem exists_fixed_physical_cut_window (j:ℕ):
    ∃ L:ℕ,2≤L ∧ exp (j:ℝ)≤L ∧ exp 1≤L ∧ ceiling 1≤sqrt (L:ℝ):=by
  obtain ⟨L,hL⟩:=exists_nat_gt (max (max (exp (j:ℝ)) (exp 1))
    (max ((ceiling 1)^2) 2))
  refine ⟨L,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)≤L from (le_max_right _ _).trans ((le_max_right _ _).trans hL.le))
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hL.le)
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans hL.le)
  · exact le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans hL.le))

#print axioms fixed_physical_cut_window
#print axioms exists_fixed_physical_cut_window
end KiwiLean.R007.Gaussian
