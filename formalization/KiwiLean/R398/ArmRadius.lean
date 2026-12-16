import KiwiLean.R398.TileBounds

/-!
# Monotonicity and scaling of the extremal conformal radius
-/

namespace KiwiLean.R398.Arm

open Set Metric
noncomputable section

def dilate (c : ℝ) (D : Set ℂ) := (fun z : ℂ => (c:ℂ)*z) '' D

private def rates (D : Set ℂ) : Set ℝ :=
  {r | ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) D ∧ ‖deriv f 0‖ = r}

private theorem origin_rates {D : Set ℂ} (h0 : 0 ∈ D) : (rates D).Nonempty :=
  ⟨_,fun _ => 0,rfl,differentiableOn_const _,fun _ _ => h0,rfl⟩

private theorem rates_bound {D : Set ℂ} {R : ℝ} (h : D ⊆ closedBall 0 R) : BddAbove (rates D) := by
  refine ⟨R,?_⟩
  rintro t ⟨f,zero,diff,sub,rfl⟩
  have maps : MapsTo f (ball 0 1) (closedBall (f 0) R) := by
    rw [zero];exact fun _ hx => h (sub hx)
  simpa only [div_one] using Complex.norm_deriv_le_div_of_mapsTo_ball diff maps zero_lt_one

theorem crad_mono {D E : Set ℂ} {R : ℝ} (h0 : 0 ∈ D) (sub : D ⊆ E)
    (bound : E ⊆ closedBall 0 R) : crad D ≤ crad E := by
  apply csSup_le (origin_rates h0)
  rintro t ⟨f,zero,diff,map,rfl⟩
  exact le_csSup (rates_bound bound) ⟨f,zero,diff,fun _ hx => sub (map hx),rfl⟩

private theorem scaled_le {D E : Set ℂ} {c R : ℝ} (h0 : 0 ∈ D) (cp : 0 < c)
    (sub : MapsTo (fun z : ℂ => (c:ℂ)*z) D E) (bound : E ⊆ closedBall 0 R) :
    c * crad D ≤ crad E := by
  rw [mul_comm,← le_div_iff₀ cp]
  apply csSup_le (origin_rates h0)
  rintro t ⟨f,zero,diff,map,rfl⟩
  rw [le_div_iff₀ cp,mul_comm]
  apply le_csSup (rates_bound bound)
  refine ⟨fun z => (c:ℂ)*f z,by simp [zero],diff.const_mul _,fun _ hx => sub (map hx),?_⟩
  have fd := diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  rw [deriv_const_mul _ fd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]

theorem dilate_bound {D : Set ℂ} {c R : ℝ} (cp : 0 < c) (bound : D ⊆ closedBall 0 R) :
    dilate c D ⊆ closedBall 0 (c*R) := by
  rintro z ⟨w,hw,rfl⟩
  have wb := bound hw
  rw [mem_closedBall,dist_zero_right] at wb ⊢
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
  exact mul_le_mul_of_nonneg_left wb cp.le

theorem crad_scale {D : Set ℂ} {c R : ℝ} (h0 : 0 ∈ D) (cp : 0 < c)
    (bound : D ⊆ closedBall 0 R) : crad (dilate c D) = c * crad D := by
  have zero : 0 ∈ dilate c D := ⟨0,h0,mul_zero _⟩
  have sub : MapsTo (fun z : ℂ => ((c⁻¹:ℝ):ℂ)*z) (dilate c D) D := by
    rintro z ⟨w,hw,rfl⟩
    dsimp only
    rwa [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr cp.ne')]
  exact le_antisymm ((inv_mul_le_iff₀ cp).mp (scaled_le zero (inv_pos.mpr cp) sub bound))
    (scaled_le h0 cp (fun z hz => ⟨z,hz,rfl⟩) (dilate_bound cp bound))

end
end KiwiLean.R398.Arm
