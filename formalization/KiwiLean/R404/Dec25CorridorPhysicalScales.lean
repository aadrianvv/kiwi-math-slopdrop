import KiwiLean.R404.Dec25CorridorSeamBudget
import KiwiLean.R404.Dec25CorridorStableLeafAxis

/-! The two affordable gluing radii, the long reach and the number of row
points all come from literal floors on the requested mesh.  These bounds
include uniformity over every lattice vertex of a fixed bounded polygon,
rather than just convergence for one chosen site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Real Set
open KiwiLean.R404.GPSRoom
open scoped Topology

theorem scaled_constant (R:ℕ→ℝ)(inf:Tendsto R atTop atTop)(c:ℝ):
    Tendsto (fun n=>c/R n) atTop (𝓝 0):=by
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp inf
  simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul c

theorem ordered_scales (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {p q b:ℝ}(pp:0 < p)(pq:p < q)(qb:4*q < b):
    ∀ᶠ n in atTop,let r:=cellsAt (R n) p;let h:=cellsAt (R n) q; let H:=cellsAt (R n) b
      0 < r ∧ r+2≤h ∧ 20≤h ∧ 3*(h+1)+1≤H ∧ r+(h+1)≤H:=by
  have qp:=pp.trans pq
  have bp:0 < b:=by linarith
  have rr:=cellsAt_scaled R rp inf pp.le
  have hh:=cellsAt_scaled R rp inf qp.le
  have BB:=cellsAt_scaled R rp inf bp.le
  have one:∀ᶠ n in atTop, 0/(R n) < (cellsAt (R n) p:ℝ)/R n:=(scaled_constant R inf 0).eventually_lt rr pp
  have two:∀ᶠ n in atTop, (cellsAt (R n) p:ℝ)/R n+2/R n < (cellsAt (R n) q:ℝ)/R n:=
    (rr.add (scaled_constant R inf 2)).eventually_lt hh (by simpa only [add_zero] using pq)
  have fine:∀ᶠ n in atTop,20/R n < (cellsAt (R n) q:ℝ)/R n:=(scaled_constant R inf 20).eventually_lt hh qp
  have big:∀ᶠ n in atTop,3*((cellsAt (R n) q:ℝ)/R n)+4/R n < (cellsAt (R n) b:ℝ)/R n:=
    ((hh.const_mul 3).add (scaled_constant R inf 4)).eventually_lt BB (by linarith)
  filter_upwards [one,two,fine,big] with n a c d e
  have a':(0:ℕ) < cellsAt (R n) p:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp a
  rw [←add_div] at c
  rw [←mul_div_assoc,←add_div] at e
  have c':cellsAt (R n) p+2 < cellsAt (R n) q:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp c
  have d':20 < cellsAt (R n) q:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp d
  have e':3*cellsAt (R n) q+4 < cellsAt (R n) b:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp e
  exact ⟨a',c'.le,d'.le,by omega,by omega⟩

theorem physical_rates {B d:ℝ}(bp:0 < B)(dp:0 < d):
    ∀ᶠ m:ℕ in atTop,0 < 1/(m:ℝ)^9 ∧ 1/(m:ℝ)^9 < 1/(m:ℝ) ∧
      4*(1/(m:ℝ)) < B ∧ 1/(m:ℝ)^9+1/(m:ℝ) < d:=by
  have inv:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have small:Tendsto (fun m:ℕ=>1/(m:ℝ)^9+1/(m:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,inv_pow,zero_pow (by decide:(9:ℕ)≠0),zero_add] using (inv.pow 9).add inv
  have t:Tendsto (fun m:ℕ=>4*(1/(m:ℝ))) atTop (𝓝 0):=by simpa only [one_div,mul_zero] using inv.const_mul (4:ℝ)
  filter_upwards [eventually_gt_atTop (1:ℕ),t.eventually_lt_const bp,small.eventually_lt_const dp] with m mp h k
  have one:1 < (m:ℝ):=by exact_mod_cast mp
  have pos:0 < (m:ℝ):=by linarith
  have pw:(m:ℝ) < (m:ℝ)^9:=by
    calc (m:ℝ)=1*m:=by ring
         _ < (m:ℝ)^8*m:=mul_lt_mul_of_pos_right (one_lt_pow₀ one (by decide:(8:ℕ)≠0)) pos
         _=(m:ℝ)^9:=by ring
  exact ⟨by positivity,one_div_lt_one_div_of_lt pos pw,h,k⟩

theorem physical_row_span (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (a b:ℝ)(A m:ℕ)(mp:0 < m)(width:b < a-1+(A:ℝ)):
    ∀ᶠ n in atTop,∀z:ℤ, a≤(z:ℝ)/R n → (z:ℝ)/R n≤b →
       ⌊(a-1)*R n⌋≤z ∧ z < ⌊(a-1)*R n⌋+(((A*m^9)*cellsAt (R n) (1/(m:ℝ)^9):ℕ):ℤ):=by
  let base:=fun n=>⌊(a-1)*R n⌋
  let r:=fun n=>cellsAt (R n) (1/(m:ℝ)^9)
  have hbase:=floor_signed_scaled R rp inf (a-1)
  have lim:=cellsAt_scaled R rp inf (p:=1/(m:ℝ)^9) (by positivity)
  have nonzero:(m:ℝ)≠0:=by exact_mod_cast mp.ne'
  have eval:((A*m^9:ℕ):ℝ)*(1/(m:ℝ)^9)=A:=by push_cast; field_simp
  have total:Tendsto (fun n=>((base n:ℝ)+((A*m^9:ℕ):ℝ)*r n)/R n) atTop (𝓝 (a-1+(A:ℝ))):=by
    have hh:Tendsto (fun n=>((base n:ℝ)+((A*m^9:ℕ):ℝ)*r n)/R n) atTop (𝓝 (a-1+((A*m^9:ℕ):ℝ)*(1/(m:ℝ)^9))):=by
      simpa only [base,r,add_div,mul_div_assoc] using hbase.add (lim.const_mul ((A*m^9:ℕ):ℝ))
    rwa [eval] at hh
  filter_upwards [hbase.eventually_lt_const (show a-1 < a by linarith),total.eventually_const_lt width] with n lower upper z lo hi
  constructor
  · exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp (lower.trans_le lo)).le
  · have zz: (z:ℝ) < (base n:ℝ)+((A*m^9:ℕ):ℝ)*r n :=
      (div_lt_div_iff_of_pos_right (rp n)).mp (hi.trans_lt upper)
    have bound': z < base n + (((A*m^9)*r n:ℕ):ℤ) := by exact_mod_cast zz
    exact bound'

theorem phys_bank_gap {R B:ℝ}(rp:0 < R)(bp:0≤B){P Q:Set Site}
    (separate:∀p∈P,∀q∈Q,2*B < (latticeDist p q:ℝ)/R):
    ∀p∈P,∀q∈Q,2*cellsAt R B < latticeDist p q:=by
  intro p hp q hq
  have fl:(cellsAt R B:ℝ)≤R*B:=Nat.floor_le (mul_nonneg rp.le bp)
  have bound:=(lt_div_iff₀ rp).mp (separate p hp q hq)
  exact_mod_cast (by linarith : 2*(cellsAt R B:ℝ) < (latticeDist p q:ℝ))

#print axioms ordered_scales
#print axioms physical_rates
#print axioms physical_row_span
#print axioms phys_bank_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

