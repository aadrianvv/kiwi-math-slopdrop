import KiwiLean.R398.PeelSquareSign

/-! # Alternating endpoint paths in the disk must meet
An explicit two-coordinate map uses ratios of affine supporting scores.
Its injectivity follows from the actual intersection of the two straight
chords. The existing logarithmic square lemma then forces the intersection
of the arbitrary paths. No Jordan curve theorem is invoked. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set Real
open scoped Topology
noncomputable section

def cDot (a w : ℂ) : ℝ := a.re*w.re+a.im*w.im

def cDet (a w : ℂ) : ℝ := a.re*w.im-a.im*w.re

def supportScore (a w : ℂ) : ℝ := 1-cDot a w

def chordRatio (a c w : ℂ) : ℝ :=
  supportScore a w/(supportScore a w+supportScore c w)

def chordAt (a c : ℂ) (t : ℝ) : ℂ := a+(t:ℂ)*(c-a)

theorem score_sq (a w : ℂ) :
    2*supportScore a w=2-‖a‖^2-‖w‖^2+‖a-w‖^2 := by
  simp only [supportScore,cDot,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem score_nonneg {a w : ℂ} (ha : ‖a‖≤1) (hw : ‖w‖≤1) : 0≤supportScore a w := by
  have asq : ‖a‖^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ha
  have wsq : ‖w‖^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hw
  linarith only [score_sq a w,asq,wsq,sq_nonneg ‖a-w‖]

theorem score_pos {a w : ℂ} (ha : ‖a‖≤1) (hw : ‖w‖≤1) (ne : a≠w) :
    0<supportScore a w := by
  have asq : ‖a‖^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ha
  have wsq : ‖w‖^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hw
  linarith only [score_sq a w,asq,wsq,pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2]

theorem score_self {a : ℂ} (ha : ‖a‖=1) : supportScore a a=0 := by
  have h := score_sq a a
  rw [ha,sub_self,norm_zero] at h
  linarith

theorem ratio_denom_pos {a c w : ℂ} (ha : ‖a‖≤1) (hc : ‖c‖≤1) (hw : ‖w‖≤1)
    (ac : a≠c) : 0<supportScore a w+supportScore c w := by
  by_cases aw : a=w
  · have cw : c≠w := fun h => ac (aw.trans h.symm)
    exact add_pos_of_nonneg_of_pos (score_nonneg ha hw) (score_pos hc hw cw)
  · exact add_pos_of_pos_of_nonneg (score_pos ha hw aw) (score_nonneg hc hw)

theorem ratio_left {a c : ℂ} (ha : ‖a‖=1) : chordRatio a c a=0 := by
  rw [chordRatio,score_self ha,zero_div]

theorem ratio_right {a c : ℂ} (ha : ‖a‖=1) (hc : ‖c‖=1) (ac : a≠c) : chordRatio a c c=1 := by
  rw [chordRatio,score_self hc,add_zero,div_self (score_pos ha.le hc.le ac).ne']

theorem ratio_between {a c w : ℂ} (ha : ‖a‖=1) (hc : ‖c‖=1) (hw : ‖w‖≤1)
    (aw : a≠w) (cw : c≠w) : chordRatio a c w∈Ioo 0 1 := by
  have a₀ := score_pos ha.le hw aw
  have c₀ := score_pos hc.le hw cw
  exact ⟨div_pos a₀ (add_pos a₀ c₀), (div_lt_one (add_pos a₀ c₀)).mpr
    (lt_add_of_pos_right _ c₀)⟩

theorem ratio_cont {a c : ℂ} (ha : ‖a‖=1) (hc : ‖c‖=1) (ac : a≠c) {p : ℝ → ℂ}
    (cp : Continuous p) (inside : ∀ t, ‖p t‖≤1) : Continuous (fun t => chordRatio a c (p t)) := by
  have a₀ : Continuous (fun t => supportScore a (p t)) := by unfold supportScore cDot; fun_prop
  have c₀ : Continuous (fun t => supportScore c (p t)) := by unfold supportScore cDot; fun_prop
  exact a₀.div (a₀.add c₀) (fun t => (ratio_denom_pos ha.le hc.le (inside t) ac).ne')

theorem chord_norm_sq (a c : ℂ) (t : ℝ) :
    ‖chordAt a c t‖^2=(1-t)*‖a‖^2+t*‖c‖^2-t*(1-t)*‖c-a‖^2 := by
  simp only [chordAt,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im]
  ring

theorem chord_inside {a c : ℂ} (ha : ‖a‖=1) (hc : ‖c‖=1) (ac : a≠c)
    {t : ℝ} (ht : t∈Ioo 0 1) : ‖chordAt a c t‖<1 := by
  have h := chord_norm_sq a c t
  rw [ha,hc] at h
  have pos := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ac.symm)) 2)
  have hs : ‖chordAt a c t‖^2 < (1:ℝ)^2 := by
    rw [one_pow]
    linarith only [h,pos]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem score_on_chord (a c w : ℂ) (t : ℝ) :
    supportScore (chordAt a c t) w=(1-t)*supportScore a w+t*supportScore c w := by
  simp only [supportScore,cDot,chordAt,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im]
  ring

theorem ratios_injective {a b c d X Y : ℂ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (ac : a≠c) (bd : b≠d) (hx : ‖X‖≤1) (hy : ‖Y‖≤1)
    {t u : ℝ} (ht : t∈Ioo 0 1) (meet : chordAt a c t=chordAt b d u)
    (transverse : cDet (c-a) (d-b)≠0)
    (ratio₁ : chordRatio a c X=chordRatio a c Y) (ratio₂ : chordRatio b d X=chordRatio b d Y) :
    X=Y := by
  let k := (supportScore a X+supportScore c X)/(supportScore a Y+supportScore c Y)
  let l := (supportScore b X+supportScore d X)/(supportScore b Y+supportScore d Y)
  have dy := (ratio_denom_pos ha.le hc.le hy ac).ne'
  have ey := (ratio_denom_pos hb.le hd.le hy bd).ne'
  have ka : supportScore a X = k*supportScore a Y := by
    have := (div_eq_div_iff (ratio_denom_pos ha.le hc.le hx ac).ne' dy).mp ratio₁
    dsimp [k]; field_simp; linarith
  have kc : supportScore c X = k*supportScore c Y := by
    have total : k*(supportScore a Y+supportScore c Y)=supportScore a X+supportScore c X := by
      exact div_mul_cancel₀ _ dy
    rw [mul_add] at total
    linarith only [ka,total]
  have lb : supportScore b X = l*supportScore b Y := by
    have := (div_eq_div_iff (ratio_denom_pos hb.le hd.le hx bd).ne' ey).mp ratio₂
    dsimp [l]; field_simp; linarith
  have ld : supportScore d X = l*supportScore d Y := by
    have total : l*(supportScore b Y+supportScore d Y)=supportScore b X+supportScore d X := by
      exact div_mul_cancel₀ _ ey
    rw [mul_add] at total
    linarith only [lb,total]
  have common : k=l := by
    have q₀ : supportScore (chordAt a c t) X=k*supportScore (chordAt a c t) Y := by
      rw [score_on_chord,score_on_chord,ka,kc]
      ring
    have q₁ : supportScore (chordAt a c t) X=l*supportScore (chordAt a c t) Y := by
      rw [meet,score_on_chord,score_on_chord,lb,ld]; ring
    have ball := chord_inside ha hc ac ht
    have pos : 0<supportScore (chordAt a c t) Y := by
      have wsq : ‖Y‖^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hy
      have hsq : ‖chordAt a c t‖^2<1 :=
        by simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr ball
      linarith only [score_sq (chordAt a c t) Y,wsq,hsq,sq_nonneg ‖chordAt a c t-Y‖]
    exact mul_right_cancel₀ pos.ne' (q₀.symm.trans q₁)
  rw [← common] at lb ld
  let W := X-(k:ℂ)*Y
  have dd (a : ℂ) (eq : supportScore a X=k*supportScore a Y) : cDot a W=1-k := by
    simp only [supportScore,cDot] at eq
    simp only [cDot,W,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    linear_combination -eq
  have f : cDot (c-a) W=0 := by
    have h₀ := dd c kc
    have h₁ := dd a ka
    simp only [cDot,Complex.sub_re,Complex.sub_im] at h₀ h₁ ⊢
    linear_combination h₀-h₁
  have g : cDot (d-b) W=0 := by
    have h₀ := dd d ld
    have h₁ := dd b lb
    simp only [cDot,Complex.sub_re,Complex.sub_im] at h₀ h₁ ⊢
    linear_combination h₀-h₁
  have re : cDet (c-a) (d-b)*W.re=0 := by
    simp only [cDet,cDot] at f g ⊢
    linear_combination (d-b).im*f-(c-a).im*g
  have im : cDet (c-a) (d-b)*W.im=0 := by
    simp only [cDet,cDot] at f g ⊢
    linear_combination (c-a).re*g-(d-b).re*f
  have z : W=0 := Complex.ext ((mul_eq_zero.mp re).resolve_left transverse)
    ((mul_eq_zero.mp im).resolve_left transverse)
  have k₁ := dd a ka
  rw [z,cDot,Complex.zero_re,Complex.zero_im,mul_zero,mul_zero,add_zero] at k₁
  have one : k=1 := by linarith
  change X-(k:ℂ)*Y=0 at z
  simpa [one] using sub_eq_zero.mp z

theorem alternating_disk_paths_meet {p q : ℝ → ℂ} {a b c d : ℂ}
    (pC : Continuous p) (qC : Continuous q) (pIn : ∀ t, ‖p t‖≤1) (qIn : ∀ t, ‖q t‖≤1)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (ac : a≠c) (bd : b≠d)
    (p₀ : p 0=a) (p₁ : p 1=c) (q₀ : q 0=b) (q₁ : q 1=d)
    {t u : ℝ} (ht : t∈Ioo 0 1) (meeting : chordAt a c t=chordAt b d u)
    (transverse : cDet (c-a) (d-b)≠0) : ∃ t u, p t=q u := by
  by_contra! no
  let f : ℝ × ℝ → ℂ := fun z =>
    ↑(chordRatio a c (q z.2)-chordRatio a c (p z.1)) +
      ↑(chordRatio b d (q z.2)-chordRatio b d (p z.1))*Complex.I
  have pA := ratio_cont ha hc ac pC pIn
  have qA := ratio_cont ha hc ac qC qIn
  have pB := ratio_cont hb hd bd pC pIn
  have qB := ratio_cont hb hd bd qC qIn
  have cf : Continuous f :=
    (Complex.continuous_ofReal.comp ((qA.comp continuous_snd).sub (pA.comp continuous_fst))).add
      ((Complex.continuous_ofReal.comp ((qB.comp continuous_snd).sub (pB.comp continuous_fst))).mul
        continuous_const)
  obtain ⟨⟨s,w⟩,eq⟩ := Banks.square cf
    (by intro w; simp [f,p₀,ratio_left ha]; exact (ratio_between ha hc (qIn w)
      (fun e => no 0 w (p₀.trans e)) (fun e => no 1 w (p₁.trans e))).1)
    (by intro w; simp [f,p₁,ratio_right ha hc ac]; exact (ratio_between ha hc (qIn w)
      (fun e => no 0 w (p₀.trans e)) (fun e => no 1 w (p₁.trans e))).2)
    (by intro s; simp [f,q₀,ratio_left hb]; exact (ratio_between hb hd (pIn s)
      (fun e => no s 0 (e.symm.trans q₀.symm)) (fun e => no s 1 (e.symm.trans q₁.symm))).1)
    (by intro s; simp [f,q₁,ratio_right hb hd bd]; exact (ratio_between hb hd (pIn s)
      (fun e => no s 0 (e.symm.trans q₀.symm)) (fun e => no s 1 (e.symm.trans q₁.symm))).2)
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp [f] at re im
  exact no s w (ratios_injective ha hb hc hd ac bd (pIn s) (qIn w) ht meeting transverse (sub_eq_zero.mp re).symm (sub_eq_zero.mp im).symm)

#print axioms alternating_disk_paths_meet

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
