import KiwiLean.P4a.PerronPair

/-! A real alternative to peripheral-spectrum arguments: centering
forces both signs to occur, hence the left-eigenvector weighted mass
strictly decreases, without any pointwise lower bound on the kernel. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {A : Op μ} {c : ℝ} {x g : V μ}

def mass (g x : V μ) := ⟪g,|x|⟫

theorem mass_cont (g : V μ) : Continuous (mass g) :=
  continuous_const.inner abs_cont

theorem mass_scale (hc : 0 ≤ c) (g x : V μ) : mass g (c • x) = c * mass g x := by
  rw [mass,abs_scale hc,real_inner_smul_right]
  rfl

theorem mass_pos (hg : ∀ᵐ w ∂μ, 0 < g w) (hne : x ≠ 0) : 0 < mass g x :=
  pair_pos hg (abs_nonneg _) (abs_nonzero hne)

theorem mass_le (hA : Positive A) (hg : 0 ≤ g) (hi : ∀ x, ⟪g,A x⟫ = ⟪g,x⟫) (x : V μ) :
    mass g (A x) ≤ mass g x := by
  have h := pair_nonneg hg (sub_nonneg.mpr (hA.abs_le x))
  rw [inner_sub_right,hi] at h
  exact sub_nonneg.mp h

private theorem abs_strict (hA : Improving A)
    (hg : ∀ᵐ w ∂μ, 0 < g w) (hz : ⟪g,x⟫ = 0) (hne : x ≠ 0) :
    ∀ᵐ w ∂μ, 0 < (A |x| - |A x|) w := by
  have hp : 0 < ⟪g,|x|⟫ := mass_pos hg hne
  have hu : |x| - x ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,hz] at hp
    exact lt_irrefl _ hp
  have hv : |x| - (-x) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,inner_neg_right,hz,neg_zero] at hp
    exact lt_irrefl _ hp
  have h := hA _ (sub_nonneg.mpr (le_abs_self x)) hu
  have h' := hA _ (sub_nonneg.mpr (neg_le_abs x)) hv
  rw [map_sub] at h
  rw [map_sub,map_neg,sub_neg_eq_add] at h'
  filter_upwards [h,h',Lp.coeFn_sub (A |x|) (A x),Lp.coeFn_add (A |x|) (A x),
    Lp.coeFn_sub (A |x|) |A x|,Lp.coeFn_abs (A x)] with w hu' hv' h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply] at hu'
  rw [h₂,Pi.add_apply] at hv'
  rw [h₃,Pi.sub_apply,h₄,sub_pos,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem mass_strict (hA : Improving A) (hg : ∀ᵐ w ∂μ, 0 < g w)
    (hi : ∀ x, ⟪g,A x⟫ = ⟪g,x⟫) (hz : ⟪g,x⟫ = 0) (hne : x ≠ 0) :
    mass g (A x) < mass g x := by
  have hg' : 0 ≤ g := (Lp.coeFn_nonneg _).mp (hg.mono fun _ h ↦ h.le)
  have hn : g ≠ 0 := by
    intro h
    have hm : 0 < ⟪g,|x|⟫ := mass_pos hg hne
    rw [h,inner_zero_left] at hm
    exact lt_irrefl _ hm
  have h := pair_pos (abs_strict hA hg hz hne) hg' hn
  rw [real_inner_comm,inner_sub_right,hi] at h
  exact sub_pos.mp h

#print axioms mass_strict
end
end KiwiLean.P4a.Perron
