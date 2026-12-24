import KiwiLean.R404.Dec24ShapeLocalAverage
import KiwiLean.R404.GridDifferences

/-! Local uniform regularity without differentiating a small-radius
remainder. Only the original unmarked short-shell estimate and one derivative
on a fixed terminal shell are needed for the exact conditional law. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter Finset Metric
open scoped Topology BigOperators Real

theorem atom_step_modulus {u:ℕ→ℝ} {D:ℝ} (hd:∀n,|u (n+1)-u n|≤D) (n k:ℕ) :
    |u k-u n| ≤ D*|(k:ℝ)-(n:ℝ)| := by
  have grow (t j:ℕ) : |u (t+j)-u t|≤D*(j:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,Nat.cast_succ,mul_add,mul_one]
      calc
        _ ≤ |u (t+j+1)-u (t+j)|+|u (t+j)-u t| := abs_sub_le .. 
        _ ≤ _ := by linarith only [hd (t+j),ih]
  rcases le_total n k with h|h
  · have hh:=grow n (k-n)
    rw [Nat.add_sub_of_le h,Nat.cast_sub h] at hh
    rwa [abs_of_nonneg (show (0:ℝ)≤(k:ℝ)-(n:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast h))]
  · have hh:=grow k (n-k)
    rw [Nat.add_sub_of_le h,Nat.cast_sub h] at hh
    rwa [abs_sub_comm (u k) (u n),abs_sub_comm (k:ℝ) (n:ℝ),abs_of_nonneg (show (0:ℝ)≤(n:ℝ)-(k:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast h))]

theorem atom_osc_from_terminal {u t:ℕ→ℝ} {n k:ℕ} {e D M δ:ℝ} (Mp:0<M) (dp:0≤D)
    (xn:|u n-t n|≤e) (xk:|u k-t k|≤e)
    (step:∀j,|t (j+1)-t j|≤D/M)
    (near:|(n:ℝ)/M-(k:ℝ)/M|≤δ) :
    |u n-u k|≤2*e+D*δ := by
  have h:=atom_step_modulus step k n
  have ex : (D/M)*|(n:ℝ)-(k:ℝ)|=D*|(n:ℝ)/M-(k:ℝ)/M| := by
    rw [←sub_div,abs_div,abs_of_pos Mp]; ring
  rw [ex] at h
  have b:= h.trans (mul_le_mul_of_nonneg_left near dp)
  have he:=abs_sub_le (u n) (t n) (u k)
  have hk:=abs_sub_le (t n) (t k) (u k)
  rw [abs_sub_comm (t k) (u k)] at hk
  linarith only [he,hk,xn,xk,b]

theorem exact_ratio_osc {pn pk qn qk l B : ℝ} (lp:0<l) (lpn:l≤pn) (lpk:l≤pk)
    (hb : |qk|≤B*pk) :
    |qn/pn-qk/pk|≤ (|qn-qk|+B*|pn-pk|)/l := by
  have hpn:=lp.trans_le lpn
  have hpk:=lp.trans_le lpk
  have eq : qn/pn-qk/pk=((qn-qk)+(qk/pk)*(pk-pn))/pn := by field_simp [hpn.ne',hpk.ne'];ring
  have hbd : |qk/pk|≤B := by
    rw [abs_div,abs_of_pos hpk]; exact (div_le_iff₀ hpk).mpr hb
  have bn : 0≤B := (abs_nonneg _).trans hbd
  rw [eq,abs_div,abs_of_pos hpn]
  apply (div_le_div_of_nonneg_right (abs_add_le ..) hpn.le).trans
  rw [abs_mul,abs_sub_comm pk pn]
  have sub : |qn-qk| + |qk/pk| * |pn-pk| ≤ |qn-qk| + B * |pn-pk| := by
    linarith only [mul_le_mul_of_nonneg_right hbd (abs_nonneg (pn-pk))]
  exact (div_le_div_of_nonneg_right sub hpn.le).trans
    (div_le_div_of_nonneg_left (add_nonneg (abs_nonneg (qn-qk)) (mul_nonneg bn (abs_nonneg (pn-pk)))) lp lpn)

#print axioms atom_osc_from_terminal
#print axioms exact_ratio_osc
end KiwiLean.R404.Shape
end
