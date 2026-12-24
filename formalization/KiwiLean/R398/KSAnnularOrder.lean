import KiwiLean.R398.PeelSquareSign

/-! # The angular order obstruction for three arms in an annulus
The proof is the logarithmic-lift crossing argument on the square of
path parameters. One lifted argument runs through the right half-plane,
the other through the left, taking incompatible values at the endpoint.
Radii may revisit the boundary levels; no monotonicity of the paths is used. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set Real
open Complex (exp_two_pi_mul_I)
open scoped Topology
noncomputable section

private theorem stay_negative_turn {f : ℝ → ℝ} (cont : Continuous f)
    (start : f 0∈Ioo (-(2*π)) 0) (side : ∀ t, cos (f t)≤0) (t : ℝ) :
    f t∈Ioo (-(2*π)) 0 := by
  let k := fun t => f t+π
  have kc : Continuous k := cont.add continuous_const
  have k0 : k 0 ∈ Ioo (-π) π := ⟨by dsimp [k]; linarith [start.1],
    by dsimp [k]; linarith [start.2]⟩
  have away (x : ℝ) : k x≠-π ∧ k x≠π := by
    constructor <;> intro hx
    · have eq : f x = -(2*π) := by dsimp [k] at hx; linarith
      have fail := side x
      rw [eq,cos_neg,cos_two_pi] at fail
      exact one_pos.not_ge fail
    · have eq : f x=0 := by dsimp [k] at hx; linarith
      have fail := side x
      rw [eq,cos_zero] at fail
      exact one_pos.not_ge fail
  have hx := Banks.stay kc k0 away t
  exact ⟨by dsimp [k] at hx; linarith [hx.1],by dsimp [k] at hx; linarith [hx.2]⟩

private theorem stay_right_half {f : ℝ → ℝ} (cont : Continuous f)
    (start : f 0∈Ioo (-π) π) (side : ∀ t, 0≤cos (f t)) (t : ℝ) :
    f t∈Ioo (-π) π := by
  apply Banks.stay cont start _ t
  intro t
  constructor <;> intro h
  · have c := side t
    rw [h,cos_neg,cos_pi] at c
    norm_num at c
  · have c := side t
    rw [h,cos_pi] at c
    norm_num at c

theorem crossed_radii {r s a b : ℝ → ℝ} {low high : ℝ}
    (cr : Continuous r) (cs : Continuous s) (ca : Continuous a) (cb : Continuous b)
    (hr : ∀ t, r t∈Icc low high) (hs : ∀ t, s t∈Icc low high)
    (r₀ : r 0=low) (s₀ : s 0=low) (r₁ : r 1=high) (s₁ : s 1=high)
    (first : a 0 < b 0) (last : b 1<a 1) :
    ∃ t u, r t=s u ∧ a t=b u := by
  by_contra! no
  let F : ℝ × ℝ → ℂ := fun p => ⟨r p.1-s p.2,a p.1-b p.2⟩
  have Fc : Continuous F := by
    have fr := (Complex.continuous_ofReal.comp ((cr.comp continuous_fst).sub (cs.comp continuous_snd)))
    have fi := (Complex.continuous_ofReal.comp ((ca.comp continuous_fst).sub (cb.comp continuous_snd)))
    have e (p : ℝ × ℝ) : F p = (↑(r p.1-s p.2) : ℂ) + ↑(a p.1-b p.2)*Complex.I := by
      apply Complex.ext <;> simp [F]
    rw [funext e]
    exact fr.add (fi.mul (show Continuous (fun _ : ℝ × ℝ => Complex.I) from continuous_const))
  have nonzero (p : ℝ × ℝ) : F p≠0 := by
    intro e
    have rr : r p.1-s p.2=0 := congrArg Complex.re e
    have aa : a p.1-b p.2=0 := congrArg Complex.im e
    exact no p.1 p.2 (sub_eq_zero.mp rr) (sub_eq_zero.mp aa)
  have simply : IsSimplyConnected (Set.univ : Set (ℝ × ℝ)) := by
    let _ := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (Set.univ : Set (ℝ × ℝ))
    infer_instance
  obtain ⟨G,cont,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp simply isOpen_univ
    Fc.continuousOn (by rintro ⟨p,_,h⟩; exact nonzero p h)
  have re (x y : ℝ) : exp (G (x,y)).re * cos (G (x,y)).im=r x-s y := by
    have e := congrArg Complex.re (eq (mem_univ (x,y)))
    change (Complex.exp (G (x,y))).re = r x-s y at e
    rwa [Complex.exp_re] at e
  have im (x y : ℝ) : exp (G (x,y)).re * sin (G (x,y)).im=a x-b y := by
    have e := congrArg Complex.im (eq (mem_univ (x,y)))
    change (Complex.exp (G (x,y))).im = a x-b y at e
    rwa [Complex.exp_im] at e
  obtain ⟨n,⟨near,above⟩,_⟩ :=
    existsUnique_sub_zsmul_mem_Ioc two_pi_pos ((G (0,0)).im) (-π)
  let L : ℝ × ℝ → ℝ := fun w => (G w).im - n • (2*π)
  have Lc : Continuous L := (Complex.continuous_im.comp (continuousOn_univ.mp cont)).sub continuous_const
  have nonnegative (x y : ℝ) (h : 0 ≤ r x - s y) : 0 ≤ cos (L (x,y)) := by
    unfold L
    rw [cos_periodic.sub_zsmul_eq]
    exact nonneg_of_mul_nonneg_right ((re x y).symm ▸ h) (exp_pos _)
  have nonpositive (x y : ℝ) (h : r x - s y ≤ 0) : cos (L (x,y)) ≤ 0 := by
    unfold L
    rw [cos_periodic.sub_zsmul_eq]
    exact nonpos_of_mul_nonpos_right ((re x y).symm ▸ h) (exp_pos _)
  have startS : sin (L (0,0)) < 0 := by
    unfold L
    rw [sin_periodic.sub_zsmul_eq]
    exact neg_of_mul_neg_right ((im 0 0).symm ▸ sub_neg.mpr first) (exp_pos _).le
  have endS : 0 < sin (L (1,1)) := by
    unfold L
    rw [sin_periodic.sub_zsmul_eq]
    exact pos_of_mul_pos_right ((im 1 1).symm ▸ sub_pos.mpr last) (exp_pos _).le
  have startR : L (0,0)∈Ioo (-π) π := by
    refine ⟨near,lt_of_le_of_ne (by dsimp [L]; linarith only [above]) ?_⟩
    intro e
    rw [e,sin_pi] at startS
    exact startS.false
  have startL : L (0,0)∈Ioo (-(2*π)) 0 := by
    refine ⟨by linarith only [startR.1,pi_pos],?_⟩
    exact lt_of_not_ge fun h => (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi h startR.2.le)) startS
  have bot := stay_right_half (Lc.comp (continuous_id.prodMk continuous_const)) startR
    (by intro t; exact nonnegative t 0 (by rw [s₀]; exact sub_nonneg.mpr (hr t).1)) 1
  have rt := stay_right_half (Lc.comp (continuous_const.prodMk continuous_id)) bot
    (by intro t; exact nonnegative 1 t (by rw [r₁]; exact sub_nonneg.mpr (hs t).2)) 1
  have lef := stay_negative_turn (Lc.comp (continuous_const.prodMk continuous_id)) startL
    (by intro t; exact nonpositive 0 t (by rw [r₀]; exact sub_nonpos.mpr (hs t).1)) 1
  have top := stay_negative_turn (Lc.comp (continuous_id.prodMk continuous_const)) lef
    (by intro t; exact nonpositive t 1 (by rw [s₁]; exact sub_nonpos.mpr (hr t).2)) 1
  exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le top.2.le rt.1.le)) endS

structure PolarTrace (l h : ℝ) where
  radius : ℝ → ℝ
  angle : ℝ → ℝ
  cont_radius : Continuous radius
  cont_angle : Continuous angle
  radial : ∀ t, radius t∈Icc l h
  start : radius 0=l
  endpt : radius 1=h

namespace PolarTrace

variable {l h : ℝ}

def draw (P : PolarTrace l h) (t : ℝ) : ℂ :=
  (P.radius t : ℂ) * Complex.exp ((P.angle t : ℂ)*Complex.I)

def shift (P : PolarTrace l h) : PolarTrace l h :=
  { P with angle := fun t => P.angle t+2*π, cont_angle := P.cont_angle.add continuous_const }

theorem shift_draw (P : PolarTrace l h) (t : ℝ) : P.shift.draw t=P.draw t := by
  unfold shift draw
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem angle_order (P Q : PolarTrace l h) (disj : ∀ t s, P.draw t≠Q.draw s)
    (start : P.angle 0<Q.angle 0) : P.angle 1<Q.angle 1 := by
  rcases lt_trichotomy (P.angle 1) (Q.angle 1) with good|eq|bad
  · exact good
  · exact (disj 1 1 (by rw [draw,draw,P.endpt,Q.endpt,eq])).elim
  · obtain ⟨t,s,r,a⟩ := crossed_radii P.cont_radius Q.cont_radius P.cont_angle Q.cont_angle
      P.radial Q.radial P.start Q.start P.endpt Q.endpt start bad
    exact (disj t s (by rw [draw,draw,r,a])).elim

theorem cyclic_angles (P Q R : PolarTrace l h)
    (pq : ∀ t s, P.draw t≠Q.draw s) (qr : ∀ t s, Q.draw t≠R.draw s)
    (rp : ∀ t s, R.draw t≠P.draw s)
    (p₀ : P.angle 0<Q.angle 0) (q₀ : Q.angle 0<R.angle 0) (r₀ : R.angle 0<P.angle 0+2*π) :
    P.angle 1<Q.angle 1 ∧ Q.angle 1<R.angle 1 ∧ R.angle 1<P.angle 1+2*π := by
  refine ⟨P.angle_order Q pq p₀,Q.angle_order R qr q₀,?_⟩
  exact R.angle_order P.shift (fun t s => by rw [shift_draw]; exact rp t s) r₀

end PolarTrace

#print axioms crossed_radii
#print axioms PolarTrace.cyclic_angles

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
