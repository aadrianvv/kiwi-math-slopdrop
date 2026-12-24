import KiwiLean.R398.PeelSquareSchwarz

/-!
# An interior polygonal path between the two chart anchors

Use two line segments meeting on the radius through the marked tip.
The lower bound 35h/24 leaves room for the Schwarz estimate in every
chain box, including boxes very close to a bank.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Crosscut

variable {V : Set Site} (D : Pointed V)

def joinPoint (h : ℝ) : ℂ := ((1-3*h : ℝ):ℂ)*D.d

def leg (h : ℝ) (K : ℕ) (c : Bool) (t : ℝ) : ℂ :=
  (1-t) • anchor (D.bank h c) h K + t • D.joinPoint h

theorem leg_start (h : ℝ) (K : ℕ) (c : Bool) : D.leg h K c 0 = anchor (D.bank h c) h K :=
  by simp [leg]

theorem leg_end (h : ℝ) (K : ℕ) (c : Bool) : D.leg h K c 1 = D.joinPoint h := by simp [leg]

theorem joinPoint_dist {h : ℝ} (hp : 0 < h) : dist (D.joinPoint h) D.d = 3*h := by
  rw [dist_comm,dist_eq_norm,joinPoint,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,
    sub_sub_cancel,norm_mul,D.unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem joinPoint_size {h : ℝ} (hs : h ≤ 1/100) : ‖D.joinPoint h‖ = 1-3*h := by
  rw [joinPoint,norm_mul,D.unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [hs])]

theorem anchor_upper {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ) (c : Bool) :
    dist (anchor (D.bank h c) h K) D.d ≤ 31*h/10 := by
  refine (dist_triangle _ (D.bank h c) _).trans ?_
  rw [anchor_dist (D.bank_norm h c) hp]
  linarith only [(D.bank_dist hp hs c).2,mul_le_mul_of_nonneg_right (buffer_le K) hp.le,hp]

theorem anchor_im {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ) (c : Bool) :
    57*h/20 ≤ |(D.d⁻¹ * anchor (D.bank h c) h K).im| := by
  have cmp := anchor_dist (D.bank_norm h c) hp K
  rw [← D.rotate_dist,dist_eq_norm] at cmp
  have le := (Complex.abs_im_le_norm _).trans_eq cmp
  rw [Complex.sub_im,D.bank_im] at le
  have sq := mul_le_mul_of_nonneg_right (buffer_le K) hp.le
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at le
  · exact le_trans (by linarith only [(abs_le.mp le).2,sq,bank_sine hp hs,hp]) (neg_le_abs _)
  · exact le_trans (by linarith only [(abs_le.mp le).1,sq,bank_sine hp hs,hp]) (le_abs_self _)

theorem leg_norm {h : ℝ} (hs : h ≤ 1/100) (K : ℕ) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖D.leg h K c t‖ ≤ (1-t)*(1-buffer K*h) + t*(1-3*h) := by
  unfold leg
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1,anchor_norm (D.bank_norm _ _) (by linarith only [hs]),D.joinPoint_size hs]

theorem leg_deep {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖D.leg h K c t‖ + buffer K*h ≤ 1 := by
  have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (buffer_le K) hp.le) ht.1
  linarith only [D.leg_norm hs K c ht,le,mul_nonneg ht.1 hp.le]

theorem leg_upper {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (D.leg h K c t) D.d ≤ 31*h/10 := by
  apply mem_closedBall.mp
  exact convex_closedBall D.d _ (mem_closedBall.mpr (D.anchor_upper hp hs K c))
    (mem_closedBall.mpr (by rw [D.joinPoint_dist hp];linarith only [hp]))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem leg_lower {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ) (c : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 35*h/24 ≤ dist (D.leg h K c t) D.d := by
  have a : 3*t*h ≤ dist (D.leg h K c t) D.d := by
    have le := norm_sub_norm_le D.d (D.leg h K c t)
    rw [D.unit,← dist_eq_norm,dist_comm] at le
    linarith only [le,D.leg_norm hs K c ht,
      mul_nonneg (sub_nonneg.mpr ht.2) (mul_pos (buffer_pos K) hp).le]
  have b : (1-t)*(57*h/20) ≤ dist (D.leg h K c t) D.d := by
    rw [← D.rotate_dist,inv_mul_cancel₀ D.nz,dist_eq_norm]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.one_im,sub_zero,leg,mul_add,mul_smul_comm,mul_smul_comm,joinPoint,
      mul_left_comm D.d⁻¹,inv_mul_cancel₀ D.nz,mul_one,Complex.add_im,Complex.smul_im,
      Complex.smul_im,Complex.ofReal_im,smul_zero,add_zero,smul_eq_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (D.anchor_im hp hs K c) (sub_nonneg.mpr ht.2)
  linarith only [hp,a,b]

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
