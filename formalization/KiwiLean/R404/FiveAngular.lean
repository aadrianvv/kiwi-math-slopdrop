import KiwiLean.R404.FiveLayout

/-! Interpolating a parametrization across two turns of a square rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Nolin.Gates

theorem cyclic_dist {r : ℕ} {a : ℤ} (ha : 0 ≤ a ∧ a ≤ 16*(r:ℤ)) :
    latticeDist 0 (cyclic r a) = r := by
  apply Int.ofNat_inj.mp
  unfold cyclic
  split <;> apply rimAt_dist <;> omega

theorem cyclic_gap {r : ℕ} {a b : ℤ} {m : ℕ} (ha : 0 ≤ a) (hb : b ≤ 16*(r:ℤ))
    (gap : a + 2*m ≤ b ∧ b + 2*m ≤ a + 8*(r:ℤ)) :
    m ≤ latticeDist (cyclic r a) (cyclic r b) := by
  unfold cyclic
  split_ifs
  · apply rimAt_gap <;> omega
  · rw [latticeDist_comm]
    apply rimAt_gap <;> omega
  · omega
  · apply rimAt_gap <;> omega

set_option maxHeartbeats 2500000 in
theorem cyclic_lip {r s : ℕ} {j k : ℤ} (le : r ≤ s)
    (fwd : k-j ≤ 22*((s:ℤ)-r)) (rev : j-k ≤ 22*((s:ℤ)-r)) :
    latticeDist (cyclic r j) (cyclic s k) ≤ 64*(s-r) := by
  unfold cyclic
  split_ifs <;> simp only [latticeDist,siteRadius,rimAt,Prod.fst_sub,Prod.snd_sub] <;>
    split_ifs <;> dsimp only <;> omega

private theorem angular_lip {r a b e f : ℤ} (rp : 0 < r) (le : e ≤ f)
    (upper : b - a ≤ 22*r) (lower : a - b ≤ 22*r) :
    lerp r a b f - lerp r a b e ≤ 22*(f-e) ∧
    lerp r a b e - lerp r a b f ≤ 22*(f-e) := by
  unfold lerp
  constructor
  · rw [sub_le_iff_le_add',← Int.add_mul_ediv_right _ _ rp.ne']
    apply Int.ediv_le_ediv rp
    linarith only [mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr le)]
  rw [sub_le_iff_le_add',← Int.add_mul_ediv_right _ _ rp.ne']
  apply Int.ediv_le_ediv rp
  linarith only [mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr le)]

def ray (p q : ℕ) (a b : ℤ) (r : ℕ) :=
  cyclic r (lerp ((q:ℤ)-p) a b ((r:ℤ)-p))

variable {p q r s m : ℕ} {a b c d : ℤ}

theorem ray_start (h : p < q) (a b : ℤ) : ray p q a b p = cyclic p a := by
  rw [ray, sub_self, (lerp_ends (by omega : 0 < (q:ℤ)-p) a b).1]

theorem ray_finish (h : p < q) (a b : ℤ) : ray p q a b q = cyclic q b := by
  rw [ray, (lerp_ends (by omega : 0 < (q:ℤ)-p) a b).2]

theorem angular_bound (h : p < q) (ha : 0 ≤ a ∧ a ≤ 16*(p:ℤ))
    (hb : 0 ≤ b ∧ b ≤ 16*(q:ℤ)) (pr : p ≤ r) (rq : r ≤ q) :
    0 ≤ lerp ((q:ℤ)-p) a b ((r:ℤ)-p) ∧
    lerp ((q:ℤ)-p) a b ((r:ℤ)-p) ≤ 16*(r:ℤ) := by
  have hq : 0 < (q:ℤ)-p := by omega
  have lo := lerp_mono hq (by omega : 0 ≤ (r:ℤ)-p) (by omega) ha.1 hb.1
  have hi := lerp_mono hq (by omega : 0 ≤ (r:ℤ)-p) (by omega)
    (show a ≤ 0+16*(p:ℤ) by omega)
    (show b ≤ 0+16*(p:ℤ)+16*((q:ℤ)-p) by omega)
  rw [lerp_shift hq] at hi
  have z : lerp ((q:ℤ)-p) 0 0 ((r:ℤ)-p) = 0 := by simp [lerp]
  rw [z] at hi lo
  omega

theorem ray_gap (h : p < q) (ha : 0 ≤ a ∧ a ≤ 16*(p:ℤ))
    (hb : 0 ≤ b ∧ b ≤ 16*(q:ℤ)) (hc : 0 ≤ c ∧ c ≤ 16*(p:ℤ))
    (hd : 0 ≤ d ∧ d ≤ 16*(q:ℤ)) (pr : p ≤ r) (rq : r ≤ q)
    (ac : a + 2*m ≤ c ∧ c + 2*m ≤ a + 8*(p:ℤ))
    (bd : b + 2*m ≤ d ∧ d + 2*m ≤ b + 8*(q:ℤ)) :
    m ≤ latticeDist (ray p q a b r) (ray p q c d r) := by
  apply cyclic_gap (angular_bound h ha hb pr rq).1 (angular_bound h hc hd pr rq).2
  have hq : 0 < (q:ℤ)-p := by omega
  have lo := lerp_mono hq (by omega : 0 ≤ (r:ℤ)-p) (by omega) ac.1
    (show b + 2*m + 0*((q:ℤ)-p) ≤ d by omega)
  have hi := lerp_mono hq (by omega : 0 ≤ (r:ℤ)-p) (by omega) ac.2
    (show d + 2*m + 0*((q:ℤ)-p) ≤ b + 8*(p:ℤ)+8*((q:ℤ)-p) by omega)
  rw [lerp_shift hq] at lo
  rw [lerp_shift hq,lerp_shift hq] at hi
  omega

theorem ray_speed (h : p < q) (rs : r ≤ s) (ab : b-a ≤ 22*((q:ℤ)-p))
    (ba : a-b ≤ 22*((q:ℤ)-p)) :
    latticeDist (ray p q a b r) (ray p q a b s) ≤ 64*(s-r) := by
  have := angular_lip (by omega : 0 < (q:ℤ)-p) (by omega : (r:ℤ)-p ≤ (s:ℤ)-p) ab ba
  unfold ray
  apply cyclic_lip rs <;> omega

end KiwiLean.R404.Triangular.Five
