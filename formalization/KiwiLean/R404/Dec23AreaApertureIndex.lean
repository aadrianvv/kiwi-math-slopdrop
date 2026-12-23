import KiwiLean.R404.Dec23VolumeRadius
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic
/-! Genuine floor and ceiling indices used in the ordinary area test. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real
open scoped Topology
theorem area_aperture_window {h:ℕ} (hp:0<h) {β A:ℝ} (βp:0<β) (βsmall:β≤1/(8*(h:ℝ))) (Alow:(h:ℝ)≤A):
    let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
    let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
    ∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ (β/2)*volumeRadius n≤(t n:ℝ) ∧ ((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
  intro t m
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have h1:1≤(h:ℝ):=by exact_mod_cast hp
  have Ap:0<A:=hr.trans_le Alow
  let b:=β/2
  have inf:Tendsto volumeRadius atTop atTop:=(tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  filter_upwards [inf.eventually_ge_atTop (2/β),eventually_gt_atTop (0:ℕ)] with n rlow np
  have rp:0<volumeRadius n:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have x0:0<β*volumeRadius n:=mul_pos βp rp
  have x2:2≤β*volumeRadius n:=by simpa only [mul_comm] using (div_le_iff₀ βp).mp rlow
  have tlo:β*volumeRadius n<(t n:ℝ)+1:=Nat.lt_floor_add_one _
  have thi:(t n:ℝ)≤β*volumeRadius n:=Nat.floor_le x0.le
  have ml:A*volumeRadius n≤(m n:ℝ):=Nat.le_ceil _
  have mpos:0<m n:=by exact_mod_cast (mul_pos Ap rp).trans_le ml
  have tpos:0<t n:=by exact_mod_cast (show (0:ℝ)<(t n:ℝ) by linarith only [x2,tlo])
  have cost:((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
    push_cast
    calc _ ≤ (3*β)*volumeRadius n:=by linarith only [thi]
         _ ≤ _:=by
           apply mul_le_mul_of_nonneg_right _ rp.le
           calc 3*β≤3*(1/(8*(h:ℝ))):=by linarith only [βsmall]
                _ ≤ _:=by field_simp [hr.ne'];norm_num
  have cap:3*t n≤m n:=by
    have hI:(1/(h:ℝ))≤h:=((div_le_one hr).mpr h1).trans h1
    exact_mod_cast cost.trans ((mul_le_mul_of_nonneg_right (hI.trans Alow) rp.le).trans ml)
  have low:b*volumeRadius n≤(t n:ℝ):=by
    have Eq:b*volumeRadius n=(β*volumeRadius n)/2:=by dsimp only [b];ring
    rw [Eq];linarith only [tlo,x2]
  exact ⟨mpos,tpos,cap,low,cost⟩

#print axioms area_aperture_window
end KiwiLean.R404.Triangular.RecordCross
end
