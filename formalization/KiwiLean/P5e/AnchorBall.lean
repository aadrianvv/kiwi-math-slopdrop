import KiwiLean.P5e.AnchorBlocks

/-! A restarted successful insertion at the distant ball stays strictly
below the target quadrant. At final horizontal exit its entire selected
chain fits between the two paid margins of the stopped-piece event. -/
namespace KiwiLean.P5e.Bonus
open Restart
open scoped NNReal ENNReal
noncomputable section

variable {x : Path} {s : ℝ≥0} {k : ℕ} {R C D L H : ℝ}

theorem insertion_rectangle (hC : 1 ≤ C) (hD : 1000*C ≤ D) (hR : 1 ≤ R)
    (h₀ : |x s 0 - 1 - D*R| ≤ R/2) (h₁ : |x s 1 - 1 + D*R| ≤ R/2)
    (h : shift x s ∈ Insertion entrance k H (C*R))
    (t : ℝ≥0) (ht : t ≤ clock entrance (shift x s) (32*k)) :
    |x (s+t) 0 - 1 - D*R| ≤ D*R/4 ∧ |x (s+t) 1 - 1 + D*R| ≤ D*R/4 := by
  have hp := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ R)
  have hq := mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ R)
  have ha := h.2 t ht 0
  have hb := h.2 t ht 1
  rw [shift_apply,Pi.sub_apply] at ha hb
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hR,hp,hq,(abs_le.mp h₀).1,(abs_le.mp h₀).2,
      (abs_le.mp ha).1,(abs_le.mp ha).2]
  rw [abs_le]
  constructor <;> linarith only [hR,hp,hq,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

theorem insertion_before (hC : 1 ≤ C) (hD : 1000*C ≤ D) (hR : 1 ≤ R)
    (h₀ : |x s 0 - 1 - D*R| ≤ R/2) (h₁ : |x s 1 - 1 + D*R| ≤ R/2)
    (h : shift x s ∈ Insertion entrance k H (C*R))
    (hs : (s:ℝ≥0∞) < entrance x) :
    (↑(s + clock entrance (shift x s) (32*k)) : ℝ≥0∞) < entrance x := by
  by_contra! hle
  have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  rw [← ENNReal.coe_toNNReal hf] at hs hle
  have ht := (ENNReal.coe_lt_coe.mp hs).le
  have hu : (entrance x).toNNReal - s ≤ clock entrance (shift x s) (32*k) :=
    tsub_le_iff_right.mpr (by rw [add_comm]; exact ENNReal.coe_le_coe.mp hle)
  have hh := (insertion_rectangle hC hD hR h₀ h₁ h _ hu).2
  rw [add_tsub_cancel_of_le ht] at hh
  have hh' : 1 ≤ x (entrance x).toNNReal 1 := hit_mem Q_closed hf 1
  have hd : 1000*1 ≤ D*R := mul_le_mul (by linarith) hR zero_le_one (by linarith)
  linarith only [hh',(abs_le.mp hh).2,hd]

theorem embedded_of_ball (hC : 1 ≤ C) (hD : 1000*C ≤ D) (hR : 1 ≤ R)
    (hL : 4*D ≤ L) (hH : 0 < H)
    (h₀ : |x s 0 - 1 - D*R| ≤ R/2) (h₁ : |x s 1 - 1 + D*R| ≤ R/2)
    (h : shift x s ∈ Insertion entrance k H (C*R))
    (hs : (s:ℝ≥0∞) < entrance x) (hf : entrance x ≠ ∞)
    (he : L*R ≤ x (entrance x).toNNReal 0 - 1) :
    parts entrance 0 x ∈ Embedded H (L*R) := by
  let T := clock entrance (shift x s) (32*k)
  have hp := insertion_before hC hD hR h₀ h₁ h hs
  rw [← ENNReal.coe_toNNReal hf] at hp
  have ht : s+T ≤ (entrance x).toNNReal := (ENNReal.coe_lt_coe.mp hp).le
  have hst : s ≤ (entrance x).toNNReal := (le_add_of_nonneg_right zero_le).trans ht
  have hscore : 4*H ≤ (score (shift x s) 0 T : ℝ) := h.1
  rcases score_spec (shift x s) 0 T with hz|ha
  · rw [hz,Nat.cast_zero] at hscore
    linarith
  have h' : Anchored x (s+0) (s+T) (score (shift x s) 0 T) :=
    ha.reindex (φ := fun u ↦ s+u) (fun _ _ hle ↦ add_le_add le_rfl hle)
      (x s) (by intro u _ _ c; rw [shift_apply,Pi.sub_apply,sub_add_cancel])
  rw [add_zero] at h'
  have hh : Anchored (clip x (entrance x).toNNReal) s (s+T) (score (shift x s) 0 T) :=
    h'.reindex (φ := id) monotone_id 0 (by
      intro u _ hu c
      simp only [id_eq,clip_apply,min_eq_left (hu.trans ht),Pi.zero_apply,add_zero])
  obtain ⟨u,hu,hv,hl⟩ := hh
  refine ⟨score (shift x s) 0 T,u,hscore,hl,?_,?_,?_,?_⟩
  · rw [hv]
    exact ht
  · change 0 ≤ clip x (entrance x).toNNReal (u 0) 0
    rw [hu,clip_apply,min_eq_left hst]
    have hd := mul_le_mul_of_nonneg_right (show 1000 ≤ D by linarith) (by linarith : 0 ≤ R)
    linarith only [hd,hR,(abs_le.mp h₀).1]
  · change 1-L*R ≤ clip x (entrance x).toNNReal (u 0) 1
    rw [hu,clip_apply,min_eq_left hst]
    have hd := mul_le_mul_of_nonneg_right (show 1000 ≤ D by linarith) (by linarith : 0 ≤ R)
    have hℓ := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ R)
    linarith only [hd,hℓ,hR,(abs_le.mp h₁).1]
  intro c
  change clip x (entrance x).toNNReal (u (score (shift x s) 0 T)) c + 1 ≤
    clip x (entrance x).toNNReal (entrance x).toNNReal c
  rw [hv,clip_apply,clip_apply,min_self,min_eq_left ht]
  have hd : 1000*1 ≤ D*R := mul_le_mul (by linarith) hR zero_le_one (by linarith)
  have hr := insertion_rectangle hC hD hR h₀ h₁ h T le_rfl
  fin_cases c
  · change x (s+T) 0 + 1 ≤ x (entrance x).toNNReal 0
    have hℓ := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ R)
    linarith only [hd,hℓ,he,(abs_le.mp hr.1).2]
  change x (s+T) 1 + 1 ≤ x (entrance x).toNNReal 1
  have hy : 1 ≤ x (entrance x).toNNReal 1 := hit_mem Q_closed hf 1
  linarith only [hd,hy,(abs_le.mp hr.2).2]

#print axioms insertion_before
#print axioms embedded_of_ball
end
end KiwiLean.P5e.Bonus