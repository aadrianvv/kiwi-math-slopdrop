import KiwiLean.R404.GateRim

/-! Quantitative estimates for the square rim coordinate. Linear
interpolation followed by integer division respects integral affine
bounds, including the wrap-around gap between the last and first arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set

set_option maxHeartbeats 1500000 in
theorem rimKey_gap {x y : Site} {R m : ℕ} (hx : latticeDist 0 x = R)
    (hy : latticeDist 0 y = R) (far : 2*m < latticeDist x y)
    (le : rimKey R x ≤ rimKey R y) :
    rimKey R x + 2*(m:ℤ) ≤ rimKey R y ∧
    rimKey R y + 2*(m:ℤ) ≤ rimKey R x + 8*(R:ℤ) := by
  simp only [latticeDist,sub_zero,siteRadius,Prod.fst_sub,Prod.snd_sub] at hx hy far
  unfold rimKey at le ⊢
  split_ifs at le ⊢ <;> omega

set_option maxHeartbeats 1500000 in
theorem rimAt_gap {r j k : ℤ} {m : ℕ} (lo : 0 ≤ j) (hi : k ≤ 10*r)
    (straight : j + 2*(m:ℤ) ≤ k) (wrap : k + 2*(m:ℤ) ≤ j + 8*r) :
    m ≤ latticeDist (rimAt r j) (rimAt r k) := by
  simp only [latticeDist,siteRadius,rimAt,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> dsimp only <;> omega

set_option maxHeartbeats 1500000 in
theorem rimAt_lip {r s j k : ℤ} (rp : 0 ≤ r) (le : r ≤ s)
    (fwd : k-j ≤ 18*(s-r)) (rev : j-k ≤ 18*(s-r)) :
    (latticeDist (rimAt r j) (rimAt s k) : ℤ) ≤ 27*(s-r) := by
  simp only [latticeDist,siteRadius,rimAt,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> dsimp only <;> omega

def lerp (r a b e : ℤ) : ℤ := ((r-e)*a + e*b) / r

theorem lerp_mono {r a b c d e : ℤ} (rp : 0 < r) (ep : 0 ≤ e) (er : e ≤ r)
    (ac : a ≤ c) (bd : b ≤ d) : lerp r a b e ≤ lerp r c d e :=
  Int.ediv_le_ediv rp (add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr er))
    (mul_le_mul_of_nonneg_left bd ep))

theorem lerp_shift {r : ℤ} (rp : 0 < r) (a b e t u : ℤ) :
    lerp r (a+t) (b+t+u*r) e = lerp r a b e + t + u*e := by
  unfold lerp
  rw [show (r-e)*(a+t) + e*(b+t+u*r) = (r-e)*a + e*b + (t+u*e)*r by ring,
    Int.add_mul_ediv_right _ _ rp.ne']
  ring

theorem lerp_lip {r a b e f : ℤ} (rp : 0 < r) (le : e ≤ f)
    (upper : b - a ≤ 18*r) (lower : a - b ≤ 18*r) :
    lerp r a b f - lerp r a b e ≤ 18*(f-e) ∧
    lerp r a b e - lerp r a b f ≤ 18*(f-e) := by
  unfold lerp
  constructor
  · rw [sub_le_iff_le_add',← Int.add_mul_ediv_right _ _ rp.ne']
    apply Int.ediv_le_ediv rp
    linarith only [mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr le)]
  rw [sub_le_iff_le_add',← Int.add_mul_ediv_right _ _ rp.ne']
  apply Int.ediv_le_ediv rp
  linarith only [mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr le)]

theorem lerp_ends {r : ℤ} (rp : 0 < r) (a b : ℤ) :
    lerp r a b 0 = a ∧ lerp r a b r = b := by
  simp [lerp,Int.mul_ediv_cancel_left _ rp.ne']

theorem lerp_inside {r a b e : ℤ} (rp : 0 < r) (ep : 0 ≤ e) (er : e ≤ r)
    (ap : 0 ≤ a) (ar : a ≤ 8*r) (bp : 0 ≤ b) (br : b ≤ 18*r) :
    0 ≤ lerp r a b e ∧ lerp r a b e ≤ 10*(r+e) := by
  have low := lerp_mono rp ep er ap bp
  have high := lerp_mono rp ep er (show a ≤ 0+10*r by omega)
    (show b ≤ 0+10*r+10*r by omega)
  rw [lerp_shift rp] at high
  simp only [lerp,mul_zero,add_zero,Int.zero_ediv] at low
  have z : lerp r 0 0 e = 0 := by simp [lerp]
  rw [z] at high
  constructor
  · exact low
  omega

theorem lerp_gap {r a b c d e m : ℤ} (rp : 0 < r) (ep : 0 ≤ e) (er : e ≤ r)
    (ac : a + 2*m ≤ c) (bd : b + 2*m ≤ d)
    (ca : c + 2*m ≤ a + 8*r) (db : d + 2*m ≤ b + 16*r) :
    lerp r a b e + 2*m ≤ lerp r c d e ∧
    lerp r c d e + 2*m ≤ lerp r a b e + 8*(r+e) := by
  have low := lerp_mono rp ep er ac (show b + 2*m + 0*r ≤ d by omega)
  have high := lerp_mono rp ep er ca (show d + 2*m + 0*r ≤ b + 8*r + 8*r by omega)
  rw [lerp_shift rp] at low
  rw [lerp_shift rp,lerp_shift rp] at high
  omega

#print axioms rimAt_lip
#print axioms lerp_gap
end KiwiLean.R404.Triangular.Nolin.Gates
