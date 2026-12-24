import KiwiLean.R552.QuadraticNonblock

/-! The quantitative low-activity bridge also works at (1/(12d)).
This supports a smaller initial coefficient range without a Catalan input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_toggle_gap_twelve {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 1/(12*(d:ℝ)) ≤ x) :
    (lowToggleMass G + (d:ℝ)*Switch.triangles G)/(38400000*(d:ℝ)^4) ≤
      logDiscrepancy G q d x := by
  let a : ℝ := 1/(24*(d:ℝ))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 2*a = 1/(12*(d:ℝ)) := by dsimp [a]; field_simp; norm_num
  have hbd : (2*a)*(d:ℝ) ≤ 1/6 := by rw [hb]; field_simp; norm_num
  have H (t : ℝ) (ht₀ : a ≤ t) (ht₁ : t ≤ 2*a) :
      t*lowToggleMass G/16 + Switch.triangles G/2 ≤
        gibbsMean G t (fun M => freeDegreeSquare G M + orderedFreeTriangles G M) :=
    lowActivity_actual_energy G hd hr (ha.le.trans ht₀)
      ((mul_le_mul_of_nonneg_right ht₁ hd'.le).trans hbd)
  have L : a^4*lowToggleMass G/80 + a^3*Switch.triangles G/10 ≤ logDiscrepancy G q d x := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨D,rfl⟩
    exact low_activity_interval_gap_at G hn hr (lowToggleMass_nonneg G)
      (Switch.triangles_nonneg G) ha (by exact_mod_cast hbd) (hb.symm ▸ hx) H
  have hW : (lowToggleMass G)/(38400000*(d:ℝ)^4) ≤ a^4*lowToggleMass G/80 := by
    have H' := div_le_div_of_nonneg_left (lowToggleMass_nonneg G)
      (show 0 < 26542080*(d:ℝ)^4 by positivity)
      (show 26542080*(d:ℝ)^4 ≤ 38400000*(d:ℝ)^4 by nlinarith [show 0 ≤ (d:ℝ)^4 by positivity])
    have he : a^4*lowToggleMass G/80 = lowToggleMass G/(26542080*(d:ℝ)^4) := by
      dsimp [a]; field_simp; ring
    rwa [he]
  have hT : (d:ℝ)*Switch.triangles G/(38400000*(d:ℝ)^4) ≤ a^3*Switch.triangles G/10 := by
    have H' := div_le_div_of_nonneg_left (Switch.triangles_nonneg G)
      (show 0 < 138240*(d:ℝ)^3 by positivity)
      (show 138240*(d:ℝ)^3 ≤ 38400000*(d:ℝ)^3 by nlinarith [show 0 ≤ (d:ℝ)^3 by positivity])
    have he : a^3*Switch.triangles G/10 = Switch.triangles G/(138240*(d:ℝ)^3) := by
      dsimp [a]; field_simp; ring
    have hdT : (d:ℝ)*Switch.triangles G/(38400000*(d:ℝ)^4) =
      Switch.triangles G/(38400000*(d:ℝ)^3) := by field_simp
    rwa [he,hdT]
  rw [add_div]
  exact (add_le_add hW hT).trans L

theorem codegree_discrepancy_bridge_twelve {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 1/(12*(d:ℝ)) ≤ x) :
    Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3 ≤
      691200000 * logDiscrepancy G q d x := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := div_le_div_of_nonneg_right (codegree_deficit_le_toggle G hd hr)
    (show 0 ≤ (d:ℝ)^4 by positivity)
  have h₁ : (Switch.deficit G d + (d:ℝ)*Switch.triangles G)/(d:ℝ)^4 =
      Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3 := by field_simp
  have h₂ : (18*(lowToggleMass G+(d:ℝ)*Switch.triangles G))/(d:ℝ)^4 =
      691200000*((lowToggleMass G+(d:ℝ)*Switch.triangles G)/(38400000*(d:ℝ)^4)) := by
    field_simp
    ring
  rw [h₁,h₂] at h
  exact h.trans (mul_le_mul_of_nonneg_left (low_toggle_gap_twelve G hd hn hr hx) (by norm_num))

theorem lowTrace_of_nonblock_twelve {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) {x : ℝ} (hx : 1/(12*(d:ℝ)) ≤ x) :
    (1/(d:ℝ))^3 +
       (Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3) ≤
      2073600000 * logDiscrepancy G q d x := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hd2,hdef⟩ := nonblock_deficit_lower G hd hn hr hg
  have hsmall : (1/(d:ℝ))^3 ≤ 2*(Switch.deficit G d / (d:ℝ)^4) := by
    have hd2' : (2:ℝ) ≤ d := by exact_mod_cast hd2
    have Hp : (d:ℝ) ≤ 2*Switch.deficit G d := by linarith
    have hh := div_le_div_of_nonneg_right Hp (show 0 ≤ (d:ℝ)^4 by positivity)
    have hL : (1/(d:ℝ))^3 = (d:ℝ)/(d:ℝ)^4 := by field_simp
    rw [hL,←mul_div_assoc]
    exact hh
  have htri : 0 ≤ Switch.triangles G/(d:ℝ)^3 :=
    div_nonneg (Switch.triangles_nonneg G) (by positivity)
  have H := codegree_discrepancy_bridge_twelve G hd hn hr hx
  linarith

#print axioms lowTrace_of_nonblock_twelve
end KiwiLean.R552
