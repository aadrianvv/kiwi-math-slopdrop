import KiwiLean.R406.FirstSector

/-! The improved first bound on the complementary sector makes the
second continuant decay on three rays with all gaps subcritical. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open OpenGap

variable {a : ℝ} {L : ℝ → ℝ} {g C J A : ℂ → ℂ}

theorem FirstSector.exterior (S : FirstSector a 1 L g C J)
    {B : ℂ → ℂ} (G : Barrier L (gap a) (π+a) B)
    {t : ℝ} (ht : gap a ≤ |t|) (ut : |t| ≤ π+a) :
    Upper L (fun r => J (ray t r)) 0 := by
  have H := S.angle
  have E : Upper L (fun r => J (ray (gap a) r)) 0 := by
    simpa only [H.profile_edge,mul_zero] using S.upper (t := gap a) (abs_of_pos H.gap_pos).le
  have U : Upper L (fun r => J (ray (π+a) r)) 0 := by
    have V := S.upper (t := -(gap a)) (by rw [abs_neg,abs_of_pos H.gap_pos])
    rw [show π+a = -(gap a)+2*π by unfold gap; ring]
    simpa only [ray_turn,profile_neg,H.profile_edge,mul_zero] using V
  have ab : gap a < π+a := by unfold gap; linarith [H.pos]
  have w : sectorOrder a * (π+a-gap a) < π := by
    rw [show π+a-gap a = 2*a by unfold gap; ring]
    linarith [H.gamma_hi]
  have T {x : ℝ} (hx : x ∈ Icc (gap a) (π+a)) :=
    sector_improve H.order_pos ab w S.growth S.entire S.big G E U hx
  rcases le_total 0 t with pt|pt
  · rw [abs_of_nonneg pt] at ht ut
    exact T ⟨ht,ut⟩
  · rw [abs_of_nonpos pt] at ht ut
    have Q : t+2*π ∈ Icc (gap a) (π+a) := by
      unfold gap at ht ⊢
      exact ⟨by linarith, by linarith⟩
    simpa only [ray_turn] using T Q

structure SecondSector (a : ℝ) (L : ℝ → ℝ) (g C J A : ℂ → ℂ) : Prop where
  first : FirstSector a 1 L g C J
  barrier : ∃ B, Barrier L (gap a) (π+a) B
  entire : Differentiable ℂ A
  growth : OrderAtMost A (sectorOrder a)
  identity : ∀ z, J (rot a * z) * J (rot (-a) * z) = (1 + g z * A z)^2
  relation : ∀ z, (1-g z) * A z =
    g z * g (rot a^2*z) * g (rot (-a)^2*z) - g (rot a^2*z) - g (rot (-a)^2*z) + 1

namespace SecondSector
variable (S : SecondSector a L g C J A)
include S

theorem decay {t u v : ℝ} (ht : |t| < gap a)
    (hu : Upper L (fun r => J (ray (t+a) r)) u)
    (hv : Upper L (fun r => J (ray (t+-a) r)) v)
    (hr : u+v < 2 * profile a t) : RayDecay A t := by
  have P := S.first.angle
  have H : Upper L (fun r => (1 + g (ray t r) * A (ray t r))^2) (u+v) := by
    apply (hu.mul hv).congr_norm
    intro r
    rw [←S.identity,rot_ray,rot_ray]
  have D : Upper L (fun r => A (ray t r) * g (ray t r)) (max 0 ((u+v)/2)) := by
    apply (H.of_square.sub_one S.first.big).congr_norm
    intro r
    rw [add_comm,add_sub_cancel_right,mul_comm]
  apply (D.cancel (S.first.main.down t (ht.trans P.gap_lt))).tendsto_zero S.first.big
  rw [one_mul,sub_neg]
  exact max_lt (P.profile_pos ht) (by linarith)

theorem center : RayDecay A 0 := by
  have P := S.first.angle
  have hp := P.pos
  have wp := P.weight_pos
  refine S.decay (u := 2*(weight a - 1/weight a)*profile a (0+a))
    (v := 2*(weight a - 1/weight a)*profile a (0+-a))
    (by simpa using P.gap_pos)
    (S.first.upper (by simpa [abs_of_pos hp] using P.lt_gap.le))
    (S.first.upper (by simpa [abs_of_pos hp] using P.lt_gap.le)) ?_
  simp only [zero_add,profile_neg]
  rw [show profile a 0 = 1 by simp [profile],show profile a a = weight a/2 by unfold weight profile;ring]
  field_simp
  nlinarith [P.weight_sq,mul_pos wp (sub_pos.mpr P.weight_sq)]

theorem side {t : ℝ} (low : a < t) (high : t < gap a)
    (strict : weight a - 1 / weight a < profile a t) :
    RayDecay A t ∧ RayDecay A (-t) := by
  obtain ⟨B,hB⟩ := S.barrier
  have P := S.first.angle
  have C : Upper L (fun r => J (ray (t+a) r)) 0 ∧
      Upper L (fun r => J (ray ((-t)+-a) r)) 0 := by
    have d := P.lo
    have p := P.pos
    have H := P.gap_lt
    constructor <;> apply S.first.exterior hB
    · exact le_trans (by unfold gap; linarith : gap a ≤ t+a) (le_abs_self _)
    · apply abs_le.mpr; constructor <;> linarith
    · exact le_trans (by unfold gap; linarith : gap a ≤ -(-t+-a)) (neg_le_abs _)
    · apply abs_le.mpr; constructor <;> linarith
  have w : 0 ≤ weight a - 1 / weight a := sub_nonneg.mpr
    ((div_le_iff₀ P.weight_pos).mpr (by simpa only [sq] using S.first.angle_bound))
  have U (s : ℝ) (hs : |s| ≤ gap a) :
      Upper L (fun r => J (ray s r)) (2*(weight a - 1/weight a)) := by
    apply (S.first.upper hs).mono
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have at' : |t| < gap a := by rw [abs_of_pos (P.pos.trans low)]; exact high
  have ap := P.pos
  exact ⟨S.decay at' C.1 (U _ (abs_le.mpr ⟨by linarith,by linarith⟩)) (by linarith),
    S.decay (by rwa [abs_neg]) (U _ (abs_le.mpr ⟨by linarith,by linarith⟩)) C.2
      (by rw [profile_neg]; linarith)⟩

theorem vanish : ∀ z, A z = 0 := by
  have P := S.first.angle
  obtain ⟨t,ta,tg,ts⟩ := P.near_edge
  obtain ⟨R,D⟩ := S.side ta tg ts
  have L := mul_lt_mul_of_pos_left tg P.order_pos
  have U : 2*π-2*t < 2 * gap a := by unfold gap;linarith
  exact three_rays_zero P.order_pos (P.pos.trans ta) (tg.trans P.gap_lt)
    (by linarith [P.order_gap,pi_pos])
    (by linarith [P.order_gap,mul_lt_mul_of_pos_left U P.order_pos])
    S.growth S.entire D S.center R

theorem exceptional : a = α := by
  have P := S.first.angle
  apply P.angle_of_weight
  have bp := P.weight_pos
  have lo : 1 ≤ weight a := by nlinarith [S.first.angle_bound]
  apply le_antisymm _ lo
  by_contra! hi
  have H (t : ℝ) (ht : |t| < gap a) :
      ∀ᶠ r in atTop, 1 < ‖J (ray t r)‖ := by
    have T : 1/weight a < weight a := (div_lt_iff₀ bp).mpr (by nlinarith)
    exact (S.first.lower ht).eventually_gt S.first.big
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr T)) (P.profile_pos ht)) 1
  obtain ⟨r,hp,hn⟩ := ((H a (by rw [abs_of_pos P.pos]; exact P.lt_gap)).and
    (H (-a) (by rw [abs_neg,abs_of_pos P.pos]; exact P.lt_gap))).exists
  have E := congrArg norm (S.identity (ray 0 r))
  rw [S.vanish,mul_zero,add_zero,one_pow,norm_one,norm_mul,rot_ray,rot_ray,zero_add,zero_add] at E
  exact (one_lt_mul_of_lt_of_le hp hn.le).ne E.symm

#print axioms exceptional
end SecondSector
end KiwiLean.R406
