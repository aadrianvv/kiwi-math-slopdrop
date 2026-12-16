import KiwiLean.R398.KSDiskCrossing
import KiwiLean.R398.CardySCPhase

/-! # Alternating angular endpoints on the actual unit circle
An exact determinant formula gives strictly opposite signs for the
two bank endpoints of a chord. Its linear interpolation yields the
transverse straight-chord intersection required by the disk crossing lemma. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set Real Boundary
open scoped Topology
noncomputable section

theorem direction_chord (a t : ℝ) :
    direction t-direction a =
      ((-(2*sin ((t-a)/2)):ℝ):ℂ)*direction ((a+t)/2-π/2) := by
  have H := SC.chord_factor (t-a)
  calc
    _ = -(direction a*(1-direction (t-a))) := by
      rw [mul_sub,mul_one,← SC.dir_add,show a+(t-a)=t by ring]
      ring
    _ = _ := by
      rw [H]
      push_cast
      rw [← mul_assoc,mul_comm (direction a) _,mul_assoc,← SC.dir_add,
         show a+((t-a)/2-π/2)=(a+t)/2-π/2 by ring]
      ring

private theorem cDet_scaled (r s : ℝ) (u v : ℂ) :
    cDet ((r:ℂ)*u) ((s:ℂ)*v)=r*s*cDet u v := by
  simp [cDet,Complex.mul_re,Complex.mul_im]
  ring

private theorem cDet_direction (s t : ℝ) : cDet (direction s) (direction t)=sin (t-s) := by
  simp only [cDet,SC.dir_re,SC.dir_im,Real.sin_sub]
  ring

theorem angular_chord_det (a c t : ℝ) :
    cDet (direction c-direction a) (direction t-direction a) =
      4*sin ((c-a)/2)*sin ((t-a)/2)*sin ((t-c)/2) := by
  rw [direction_chord a c,direction_chord a t,cDet_scaled,cDet_direction,
    show (a+t)/2-π/2-((a+c)/2-π/2)=(t-c)/2 by ring]
  ring

theorem angular_chord_neg {a c t : ℝ} (start : a<t) (tc : t<c) (hc : c<a+2*π) :
    cDet (direction c-direction a) (direction t-direction a)<0 := by
  rw [angular_chord_det]
  have p := SC.sine (sub_pos.mpr (start.trans tc)) (show c-a<2*π by linarith)
  have q := SC.sine (sub_pos.mpr start) (show t-a<2*π by linarith)
  have r := SC.sine (sub_pos.mpr tc) (show c-t<2*π by linarith)
  have ne : sin ((t-c)/2)<0 := by
    rw [show (t-c)/2= -((c-t)/2) by ring,Real.sin_neg]
    exact neg_neg_of_pos r
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) p) q) ne

theorem angular_chord_pos {a c t : ℝ} (ac : a<c) (ct : c<t) (ht : t<a+2*π) :
    0<cDet (direction c-direction a) (direction t-direction a) := by
  rw [angular_chord_det]
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (SC.sine (sub_pos.mpr ac) (by linarith))) (SC.sine (sub_pos.mpr (ac.trans ct)) (by linarith)))
    (SC.sine (sub_pos.mpr ct) (by linarith))

theorem det_parallel {v w : ℂ} (hv : v≠0) (h : cDet v w=0) :
    ∃ t : ℝ, w=(t:ℂ)*v := by
  by_cases vr : v.re=0
  · have vi : v.im≠0 := by
      intro hi
      apply hv
      apply Complex.ext <;> simpa
    refine ⟨w.im/v.im,Complex.ext ?_ ?_⟩
    · simp [cDet,vr,vi] at h
      simpa [Complex.mul_re,vr] using h
    · simp [Complex.mul_im,div_mul_cancel₀ _ vi]
  · refine ⟨w.re/v.re,Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re,div_mul_cancel₀ _ vr]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff vr).mpr
      unfold cDet at h
      linear_combination h

theorem chord_meet_of_opposite_sides {a b c d : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hc : ‖c‖=1) (hd : ‖d‖=1) (ac : a≠c) (bd : b≠d)
    (bNeg : cDet (c-a) (b-a)<0) (dPos : 0<cDet (c-a) (d-a)) :
    ∃ t u : ℝ, t∈Ioo 0 1 ∧ u∈Ioo 0 1 ∧ chordAt a c t=chordAt b d u ∧
      cDet (c-a) (d-b)≠0 := by
  let L := cDet (c-a) (b-a)
  let H := cDet (c-a) (d-a)
  have delta : 0 < H-L := sub_pos.mpr (bNeg.trans dPos)
  let u := -L/(H-L)
  have u₀ : 0<u := div_pos (neg_pos.mpr bNeg) delta
  have u₁ : u<1 := (div_lt_one delta).mpr (by dsimp [L,H]; linarith only [dPos])
  have ue : u*(H-L)= -L := div_mul_cancel₀ _ delta.ne'
  let m := chordAt b d u
  have zero : cDet (c-a) (m-a)=0 := by
    simp only [cDet,m,chordAt,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    dsimp [L,H,cDet] at ue
    linear_combination ue
  obtain ⟨t,tEq⟩ := det_parallel (sub_ne_zero.mpr ac.symm) zero
  have mt : m=chordAt a c t := by unfold chordAt; rw [← tEq]; ring
  have inside := chord_inside hb hd bd (show u∈Ioo 0 1 from ⟨u₀,u₁⟩)
  change ‖m‖<1 at inside
  rw [mt] at inside
  have sq : ‖chordAt a c t‖^2<1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr inside
  have eq := chord_norm_sq a c t
  rw [ha,hc] at eq
  have prod : 0<t*(1-t)*‖c-a‖^2 := by norm_num at eq; linarith
  have ts : 0<t*(1-t) := pos_of_mul_pos_left prod (sq_nonneg _)
  have tt : t∈Ioo 0 1 := by
    constructor
    · by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (by linarith))) ts
    · by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) ts
  refine ⟨t,u,tt,⟨u₀,u₁⟩,mt.symm,?_⟩
  have det : cDet (c-a) (d-b)=H-L := by
    simp only [cDet,L,H,Complex.sub_re,Complex.sub_im]
    ring
  rw [det]
  exact delta.ne'

theorem alternate_angles_paths_meet {p q : ℝ → ℂ} {a b c d : ℝ}
    (pC : Continuous p) (qC : Continuous q) (pIn : ∀ t, ‖p t‖≤1) (qIn : ∀ t, ‖q t‖≤1)
    (ab : a<b) (bc : b<c) (cd : c<d) (da : d<a+2*π)
    (p₀ : p 0=direction a) (p₁ : p 1=direction c)
    (q₀ : q 0=direction b) (q₁ : q 1=direction d) : ∃ t u, p t=q u := by
  have ac := (SC.dir_ne (ab.trans bc) (cd.trans da)).symm
  have bd := (SC.dir_ne (bc.trans cd) (by linarith)).symm
  have bn := angular_chord_neg ab bc (cd.trans da)
  have dp := angular_chord_pos (ab.trans bc) cd da
  obtain ⟨t,u,ht,_,meet,ind⟩ := chord_meet_of_opposite_sides (unit a) (unit b) (unit c) (unit d)
    ac bd bn dp
  exact alternating_disk_paths_meet pC qC pIn qIn (unit a) (unit b) (unit c) (unit d)
    ac bd p₀ p₁ q₀ q₁ ht meet ind

#print axioms angular_chord_det
#print axioms alternate_angles_paths_meet

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
