import KiwiLean.R404.Dec23FixedCartesianDeck
import KiwiLean.R404.TriangularArmCoreBounds
/-! Honest common spatial apertures for the fixed external crop, the
guard collar and squared test-area ratio, with no mesh-dependent
enlargement or exterior-event assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

theorem in_real_root_core (o z:Site){v R:ℝ}(v0:0≤v)(rp:0<R):
    z∈reservoirCore o ⌊v*R⌋₊ ↔ 20*(latticeDist o z:ℝ)≤v*R:=by
  rw [mem_reservoirCore,Nat.le_div_iff_mul_le (by norm_num),Nat.le_floor_iff (mul_nonneg v0 rp.le)]
  push_cast
  rw [mul_comm]

theorem scaled_root_norm {z:Site}{β R:ℝ}(bp:0<β)(rp:0<R)(inside:z∈reservoirCore 0 ⌊β*R⌋₊):
    ‖scaledEquilateral R z‖≤β:=by
  have H:=(in_real_root_core _ _ bp.le rp).mp inside
  apply (scaled_norm_of_lattice_radius rp z).trans
  apply (div_le_iff₀ rp).mpr
  linarith only [H,(Nat.cast_nonneg (latticeDist 0 z):0≤(latticeDist 0 z:ℝ))]

theorem full_crop_fits {R β U A:ℝ}(rp:0<R)(bp:0<β)(Up:0<U)(A0:0≤A)(fit:β+20*A≤U):
    ∀z∈reservoirCore 0 ⌊β*R⌋₊,boxAround z ⌊A*R⌋₊⊆(reservoirCore 0 ⌊U*R⌋₊:Set Site):=by
  intro z zi y near
  have h₁:=(in_real_root_core 0 z bp.le rp).mp zi
  have h₂:(latticeDist z y:ℝ)≤A*R:=(Nat.le_floor_iff (mul_nonneg A0 rp.le)).mp near
  have h₃:(latticeDist 0 y:ℝ)≤(latticeDist 0 z:ℝ)+(latticeDist z y:ℝ):=by exact_mod_cast latticeDist_triangle 0 z y
  apply (in_real_root_core 0 y Up.le rp).mpr
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right fit rp.le]

theorem actual_collar_choices {R β γ e:ℝ}(rp:0<R)(bp:0<β)(gp:0<γ)
    (bR:1≤β*R)(gR:1≤γ*R)(eb:e≤β)(eγ:e≤γ):
    let n:=⌊β*R⌋₊;let N:=⌈35*β*R⌉₊;let M:=⌈12*γ*R⌉₊
    n/20≤N ∧ 2*R*(16*β+e)≤N ∧ (4*γ+8*e)*R≤M ∧
    (M:ℝ)+1≤14*γ*R ∧ ((n/20+N:ℕ):ℝ)+1≤38*β*R ∧
    6*(n:ℝ)≤(16*β-β-e)*R:=by
  intro n N M
  have floor:(n:ℝ)≤β*R:=Nat.floor_le (mul_nonneg bp.le rp.le)
  have nn:0≤(n:ℝ):=Nat.cast_nonneg _
  have low:35*β*R≤(N:ℝ):=Nat.le_ceil _
  have high:(N:ℝ)<35*β*R+1:=Nat.ceil_lt_add_one (by positivity)
  have ml:12*γ*R≤(M:ℝ):=Nat.le_ceil _
  have mh:(M:ℝ)<12*γ*R+1:=Nat.ceil_lt_add_one (by positivity)
  have d:(↑(n/20:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.div_le_self n 20
  have er:=mul_le_mul_of_nonneg_right eb rp.le
  have fr:=mul_le_mul_of_nonneg_right eγ rp.le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (↑(n/20:ℕ):ℝ)≤(N:ℝ) by linarith only [d,floor,low,bR])
  · linarith only [low,er,bR]
  · linarith only [ml,fr]
  · linarith only [mh,gR]
  · push_cast
    linarith only [d,floor,high,bR]
  · linarith only [floor,er,bR]

theorem actual_outer_core_ratio {R β U:ℝ}(rp:0<R)(bp:0<β)(Up:0<U)(bR:2≤β*R)(uR:2≤U*R):
    (((reservoirCore 0 ⌊U*R⌋₊).card:ℝ)/(↑(reservoirCore 0 ⌊β*R⌋₊).card:ℝ))≤14400*(U/β)^2:=by
  let n:=⌊β*R⌋₊;let m:=⌊U*R⌋₊
  let i:ℝ:=(reservoirCore 0 n).card;let w:ℝ:=(reservoirCore 0 m).card
  have fs:β*R<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have mm:1≤m:=by apply Nat.le_floor;norm_cast;linarith only [uR]
  have low:β*R/40≤(n:ℝ)/20:=by linarith only [fs,bR]
  have low':(β*R/40)^2≤ i:=(pow_le_pow_left₀ (by positivity) low 2).trans (reservoirCore_card_lower _ _)
  have ip:0< i:=(sq_pos_of_pos (by positivity)).trans_le low'
  have high:w≤9*(U*R)^2:=(reservoirCore_card_upper 0 mm).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (mul_nonneg Up.le rp.le)) 2) (by norm_num))
  change w/i≤14400*(U/β)^2
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ ip (sq_pos_of_pos bp)]
  have l:=mul_le_mul_of_nonneg_left low' (show 0≤14400*U^2 by positivity)
  have h:=mul_le_mul_of_nonneg_right high (sq_nonneg β)
  linarith only [l,h]
#print axioms in_real_root_core
#print axioms full_crop_fits
#print axioms actual_collar_choices
#print axioms actual_outer_core_ratio
end KiwiLean.R404.Triangular.RecordCross
end
