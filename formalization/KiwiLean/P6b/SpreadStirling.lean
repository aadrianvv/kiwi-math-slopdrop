import KiwiLean.P6b.ProfileUpper

/-! A Stirling transfer for moving integer parts: the complete normalized
factorial ratio is determined by the limiting entropy correction. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

private theorem scale_cancel {A B N : ℝ} (hA : 0 < A) (hB : 0 < B) (hN : 0 < N)
    (F n E H : ℝ) :
    F / (A*N*Real.exp (-n * -E)) * (A/B * Real.exp (n*(E+H))) =
      F / (B*N*Real.exp (-n*H)) := by
  rw [mul_add,Real.exp_add,neg_mul_neg,neg_mul,Real.exp_neg]
  field_simp

theorem size_growth {m N : ℕ → ℕ} {a : ℝ} (hN : Tendsto N atTop atTop)
    (ha : 0 < a) (hm : Tendsto (fun j ↦ (m j:ℝ)/N j) atTop (𝓝 a)) :
    Tendsto m atTop atTop := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hm.eventually_const_lt (half_lt_self ha),
    hn.eventually (eventually_gt_atTop ((M:ℝ)/(a/2)))] with j hj hx hK
  have h₁ := (lt_div_iff₀ (Nat.cast_pos.mpr hj)).mp hx
  have h₂ := (div_lt_iff₀ (half_pos ha)).mp hK
  exact_mod_cast (show (M:ℝ) ≤ m j by linarith only [h₁,h₂])

theorem residual_ratio {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p : ℝ}
    (i₀ : I) (hI : Fintype.card I = t+1) (H : ℝ → ℝ) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : ℕ → I → ℕ} {N : ℕ → ℕ} {x : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)))
    : Tendsto (fun j ↦ (((∏ i, ((m j i).factorial:ℝ)) / (N j).factorial) /
        normalizer (prefactor t) H ((t:ℝ)/2) (N j) (x j)) /
        Real.exp ((N j:ℝ)*((∑ i, ((m j i:ℝ)/N j)*Real.log ((m j i:ℝ)/N j))
          + H (x j)))) atTop (𝓝 1) := by
  let _ : Nonempty I := ⟨i₀⟩
  let y (j : ℕ) (i : I) := (m j i:ℝ)/N j
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  have hg (i : I) : Tendsto (fun j ↦ m j i) atTop atTop := by
    refine size_growth hN ?_ (hm i)
    unfold branchMass
    split
    · exact hb
    · exact ha
  have hp : ∀ᶠ j in atTop, ∀ i, 0 < m j i :=
    eventually_all.mpr fun i ↦ (hg i).eventually (eventually_gt_atTop 0)
  have hc := tendsto_massConstant t y (branchMass t p i₀) hm
  rw [massConstant_branch t hI p i₀ ha.le hb.le] at hc
  have hB := ((prefactor_continuous t).tendsto p).comp hx
  have hpos := prefactor_pos ht hl hu
  have hr := hc.div hB hpos.ne'
  rw [div_self hpos.ne'] at hr
  have hh := (factorial_ratio_relative m N hg hN).mul hr
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hp,hs,
    hc.eventually_const_lt hpos,hB.eventually_const_lt hpos] with j hj h₁ h₂ h₃ h₄
  rw [stirlingModel_ratio_eq_massPrefactor (m j) (N j) hj h₁ h₂,
    massPrefactor_factor t hI]
  rw [eq_div_iff (Real.exp_ne_zero _),mul_assoc]
  exact scale_cancel h₃ h₄ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _) _ _ _ _

theorem relative {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p w : ℝ}
    (i₀ : I) (hI : Fintype.card I = t+1) (H : ℝ → ℝ) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : ℕ → I → ℕ} {N : ℕ → ℕ} {x : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)))
    (hw : Tendsto (fun j ↦ (N j:ℝ)*((∑ i, ((m j i:ℝ)/N j)*Real.log ((m j i:ℝ)/N j))
      + H (x j))) atTop (𝓝 w)) :
    Tendsto (fun j ↦ ((∏ i, ((m j i).factorial:ℝ)) / (N j).factorial) /
      normalizer (prefactor t) H ((t:ℝ)/2) (N j) (x j)) atTop (𝓝 (Real.exp w)) := by
  have hh := (residual_ratio i₀ hI H ht hl hu hN hx hs hm).mul hw.rexp
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards with j
  exact div_mul_cancel₀ _ (Real.exp_ne_zero _)

#print axioms residual_ratio
#print axioms relative
end
end KiwiLean.P6b.Spread
