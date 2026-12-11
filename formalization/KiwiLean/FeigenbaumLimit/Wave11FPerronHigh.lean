import KiwiLean.FeigenbaumLimit.Wave11FPerronTrack

namespace KiwiLean.Wave11F
open scoped BigOperators
noncomputable section

variable {n : ℕ} (x : ℝ) (hp : ∀ i<n,0<py x i)
include hp

theorem pd_small_gap (j : ℕ) (hj : j<n) (h : ∀ i≤j,4≤py x i) :
    pd x j-1≤4/py x j := by
  cases j with
  | zero =>
    change 1-1≤4/py x 0
    rw [sub_self]
    exact div_nonneg (by norm_num) (hp 0 hj).le
  | succ j =>
    have hd := pd_small_before x hp j (by omega) (fun i hi => h i (by omega))
    have hD₁ := pd_at_least_one x hp (show j≤n by omega)
    have HS : (pd x j)^2≤4 := by
      nlinarith [mul_nonneg (show 0≤2-pd x j by linarith) (show 0≤2+pd x j by linarith)]
    rw [pd_succ,add_sub_cancel_left]
    exact (div_le_div_of_nonneg_right HS (hp j (by omega)).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (hp (j+1) hj) (py_decreasing x hp (by omega)))

theorem local_potential_error (j : ℕ) (hj : j+2<n) (hh : ∀ i≤j+2,4≤py x i) :
    |potential (py x (j+2))-potential (py x (j+3))-4|≤100000*(1/py x (j+2))^3 := by
  let z := py x (j+2)
  let p := py x (j+1)
  let q := py x j
  let a := pd x j
  let b := pd x (j+1)
  let c := pd x (j+2)
  have hz : 4≤z := hh _ le_rfl
  have HZ : 0<z := by linarith
  have hpz : z≤p := py_decreasing x hp (by omega)
  have hqp : p≤q := py_decreasing x hp (by omega)
  have HDp := (high_step_gap x hp (i:=j+1) (by omega) (fun i hi => hh i (by omega))).2
  have HDq := (high_step_gap x hp (i:=j) (by omega) (fun i hi => hh i (by omega))).2
  change p-z≤8/p at HDp
  change q-p≤8/q at HDq
  have h8 : 8/p≤8/z := div_le_div_of_nonneg_left (by norm_num) HZ hpz
  have h8' : 8/q≤8/z := div_le_div_of_nonneg_left (by norm_num) HZ (hpz.trans hqp)
  have P := reciprocal_gap HZ hpz (HDp.trans h8)
  have Q := reciprocal_gap (C:=16) HZ (hpz.trans hqp) (by linarith [HDp.trans h8,HDq.trans h8',show 16/z=8/z+8/z by ring])
  have ha := pd_at_least_one x hp (show j≤n by omega)
  have ha2 := pd_small_before x hp j (by omega) (fun i hi => hh i (by omega))
  have haE := (pd_small_gap x hp j (by omega) (fun i hi => hh i (by omega))).trans
    (div_le_div_of_nonneg_left (by norm_num) HZ (hpz.trans hqp))
  have hb := pd_at_least_one x hp (show j+1≤n by omega)
  have hbE := (pd_small_gap x hp (j+1) (by omega) (fun i hi => hh i (by omega))).trans
    (div_le_div_of_nonneg_left (by norm_num) HZ hpz)
  have hc := pd_at_least_one x hp (show j+2≤n by omega)
  have hc2 := pd_small_before x hp (j+2) (by omega) (fun i hi => hh i (by omega))
  have hpApprox : |c-(1+1/z+2*(1/z)^2)|≤300*(1/z)^3 := by
    apply pivot_approx (invP:=1/p) (invQ:=1/q) (a:=a) (b:=b) (by positivity)
    · exact (div_le_iff₀ HZ).mpr (by linarith)
    · exact ha
    · exact ha2
    · linarith [show 4*(1/z)=4/z by ring]
    · change pd x (j+1)=1+pd x j^2*(1/py x j)
      rw [pd_succ,mul_one_div]
    · exact hb
    · linarith [show 4*(1/z)=4/z by ring]
    · change pd x (j+1+1)=1+pd x (j+1)^2*(1/py x (j+1))
      rw [pd_succ,mul_one_div]
    · exact P.1
    · exact P.2
    · exact Q.1
    · exact Q.2
  have hu : 1/z≤1/4 := one_div_le_one_div_of_le (by norm_num) hz
  have H := local_cancellation (show 0≤1/z by positivity) hu hc hc2 hpApprox
  rw [show j+3=j+2+1 by omega,py_succ x (j+2),potential_difference HZ.ne']
  exact H

theorem reciprocal_step_lower (i : ℕ) (hi : i<n) (hnext : 0<py x (i+1)) :
    2*(1/py x i)^3≤1/py x (i+1)-1/py x i := by
  let p := py x i
  let q := py x (i+1)
  let d := pd x i
  have Hp := hp i hi
  have Hd := pd_at_least_one x hp (show i≤n by omega)
  have Hsq : 1≤d^2 := by change 1≤pd x i^2; nlinarith [mul_nonneg (show 0≤pd x i-1 by linarith) (show 0≤pd x i+1 by linarith)]
  have he : p-q=2*d^2/p := by dsimp [p,q,d]; rw [py_succ]; ring
  change 2*(1/p)^3≤1/q-1/p
  calc
    _ = 2/(p*p*p) := by field_simp
    _ ≤ 2/(p*p*q) := div_le_div_of_nonneg_left (by norm_num) (by change 0<p*p*q; positivity)
      (mul_le_mul_of_nonneg_left (py_decreasing x hp hi) (by positivity))
    _ ≤ 2*d^2/(p*p*q) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (p-q)/(p*q) := by rw [he]; field_simp
    _ = _ := by field_simp [show p≠0 from Hp.ne',show q≠0 from hnext.ne']

#print axioms local_potential_error
#print axioms reciprocal_step_lower
end
end KiwiLean.Wave11F
