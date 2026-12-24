import KiwiLean.P4a.PerronResolvent

/-! Eigensolutions on both sides by positive-resolvent continuation.
A single positive subsolution prevents continuation past its scale. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T U : Op μ} {c q : ℝ} {x f g : V μ}

theorem transpose_eigen (hc : IsCompactOperator U) (hp : Positive U)
    (hu : ∀ x y, ⟪U y,x⟫ = ⟪y,T x⟫)
    (hx : 0 ≤ x) (hx' : x ≠ 0) (h : 0 < c) (hle : c • x ≤ T x) : Eig U := by
  refine eigen_of_block hc hp (inv_pos.mpr h) ?_
  intro t ht hs
  obtain ⟨y,hy,hy'⟩ := hs x hx
  have ha := pair_nonneg hy (sub_nonneg.mpr hle)
  rw [inner_sub_right,real_inner_smul_right] at ha
  have ht' : 0 ≤ t := (inv_nonneg.mpr h.le).trans ht
  have hb : 1 ≤ t*c := by
    simpa only [one_div] using (div_le_iff₀ h).mp (show 1/c ≤ t by rwa [one_div])
  have hd : ⟪y,x⟫ ≤ t * ⟪y,T x⟫ := by
    calc
      _ ≤ t*c * ⟪y,x⟫ := le_mul_of_one_le_left (pair_nonneg hy hx) hb
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp ha) ht'
  have he := congrArg (fun z ↦ ⟪z,x⟫) hy'
  rw [inner_sub_left,real_inner_smul_left,hu,real_inner_self_eq_norm_sq] at he
  apply (sq_pos_of_pos (norm_pos_iff.mpr hx')).not_ge
  rw [← he]
  exact sub_nonpos.mpr hd

theorem ae_positive_of_eigen (hT : Improving T) (hx : 0 ≤ x)
    (hne : x ≠ 0) (hq : 0 < q) (he : T x = q • x) : ∀ᵐ w ∂μ, 0 < x w := by
  have h := hT x hx hne
  rw [he] at h
  filter_upwards [h,Lp.coeFn_smul q x] with w hw he'
  rw [he',Pi.smul_apply,smul_eq_mul] at hw
  exact pos_of_mul_pos_right hw hq.le

structure Principal (T : Op μ) (q : ℝ) (f g : V μ) : Prop where
  pos : 0 < q
  right : T f = q • f
  left : ∀ x, ⟪g,T x⟫ = q * ⟪g,x⟫
  f_pos : ∀ᵐ w ∂μ, 0 < f w
  g_pos : ∀ᵐ w ∂μ, 0 < g w
  cross : 0 < ⟪g,f⟫

theorem principal (hT : Improving T) (hU : Improving U)
    (hc : IsCompactOperator T) (hc' : IsCompactOperator U)
    (hu : ∀ x y, ⟪U y,x⟫ = ⟪y,T x⟫)
    (hx : 0 ≤ x) (hx' : x ≠ 0) (h : 0 < c) (hle : c • x ≤ T x) :
    ∃ (q : ℝ) (f g : V μ), Principal T q f g := by
  obtain ⟨q,g,hq,hg,hg',hg''⟩ := transpose_eigen hc' hU.positive hu hx hx' h hle
  have ht (x y) : ⟪T y,x⟫ = ⟪y,U x⟫ := by
    rw [real_inner_comm,← hu,real_inner_comm]
  obtain ⟨r,f,hr,hf,hf',hf''⟩ := transpose_eigen hc hT.positive ht hg hg' hq hg''.ge
  have hp := ae_positive_of_eigen hU hg hg' hq hg''
  have hpos := pair_pos hp hf hf'
  have hl (x) : ⟪g,T x⟫ = q * ⟪g,x⟫ := by
    rw [← hu,hg'',real_inner_smul_left]
  have he := hl f
  rw [hf'',real_inner_smul_right] at he
  have heq : r = q := mul_right_cancel₀ hpos.ne' he
  subst r
  exact ⟨q,f,g,hq,hf'',hl,ae_positive_of_eigen hT hf hf' hq hf'',hp,hpos⟩

#print axioms principal
end
end KiwiLean.P4a.Perron
