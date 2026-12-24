import KiwiLean.P6b.SpreadCoercive

/-! The limiting normalized factorial cost associated to any corrected
collision estimate. In particular a zero limiting offset permits no
loss to the omitted vertices and no square-root displacement. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p Z ε d : ℝ} {H : ℝ → ℝ}
  {N : ℕ → ℕ} {x z : ℕ → ℝ} {m : ℕ → I → ℕ}

private theorem exponent_le (i₀ : I) (u : I → ℝ) (hu : u i₀ = 0)
    (hb : 0 < smallMass t p) (hba : smallMass t p < largeMass t p)
    (he : (∑ i, u i^2)+2*Z ≤ 2*(largeMass t p-smallMass t p)*d) :
    (∑ i, (u i)^2 / (2 * branchMass t p i₀ i)) +
      (Real.log (smallMass t p) - Real.log (largeMass t p))*d ≤
      -(gamma t p)*d-Z/largeMass t p := by
  have ha := hb.trans hba
  have h₁ : ∑ i, (u i)^2 / (2 * branchMass t p i₀ i) =
      (∑ i, u i^2) / (2*largeMass t p) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i=i₀
    · simp [hi,hu]
    · simp [branchMass,hi]
  rw [h₁,gamma,Real.log_div ha.ne' hb.ne']
  have hh := div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr he)
    (show 0 ≤ 2*largeMass t p by positivity)
  simp only [div_eq_mul_inv,mul_inv] at hh ⊢
  linear_combination hh

set_option maxHeartbeats 600000 in
theorem factorial_upper (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hg : 0 < gamma t p)
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p)) (hz : Tendsto z atTop (𝓝 Z))
    (hZ : 0 ≤ Z)
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)))
    (hc : ∀ᶠ j in atTop, (∑ i, (m j i:ℝ)^2) + 2*(N j:ℝ)*z j ≤ x j*(N j:ℝ)^2)
    (hε : 0 < ε) (hw : ∀ᶠ j in atTop, ε ≤ weightRatio t H (N j) (x j) (m j)) :
    ∃ (φ : ℕ → ℕ) (d R : ℝ), StrictMono φ ∧ 0 ≤ d ∧ Z ≤ (largeMass t p-smallMass t p)*d ∧
      Tendsto (fun j ↦ deviation t (N (φ j)) (x (φ j)) (m (φ j)) i₀) atTop (𝓝 d) ∧
      Tendsto (fun j ↦ weightRatio t H (N (φ j)) (x (φ j)) (m (φ j))) atTop (𝓝 R) ∧
      ε ≤ R ∧ R ≤ Real.exp (-(gamma t p)*d-Z/largeMass t p) ∧
      (d = 0 → R = 1 ∧ Z = 0 ∧ ∀ i, Tendsto (fun j ↦
        shift (N (φ j)) (m (φ j)) (branchMass t (x (φ j)) i₀) i) atTop (𝓝 0)) := by
  obtain ⟨φ,d,u,hφ,hd,hu',he⟩ := coercive i₀ hI h ht hl hu hg hN hx hz hs hm hc hε hw
  have hφ' := hφ.tendsto_atTop
  have hn : Tendsto (fun j ↦ (N (φ j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp hφ')
  have hzero : u i₀ = 0 := by
    apply tendsto_nhds_unique (hu' i₀)
    simpa [shift,branchMass,deviation] using hd.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have hs₀ : 0 ≤ ∑ i, u i^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hc' : Z ≤ (largeMass t p-smallMass t p)*d := by linarith only [hs₀,he]
  have hd' := nonneg_of_mul_nonneg_right (hZ.trans hc') (sub_pos.mpr hba)
  have hr := factorial_shift (m := m ∘ φ) i₀ hI h ht hl hu u (hN.comp hφ') (hx.comp hφ')
    (hφ'.eventually hs) hd hu'
  refine ⟨φ,d,_,hφ,hd',hc',hd,hr,ge_of_tendsto hr (hφ'.eventually hw),
    Real.exp_le_exp.mpr (exponent_le i₀ u hzero hb hba he),?_⟩
  intro hd₀
  rw [hd₀,mul_zero] at he
  have hz' : Z = 0 := by linarith only [hs₀,he,hZ]
  have hu₀ (i : I) : u i = 0 := by
    have hh : u i^2 ≤ ∑ j, u j^2 :=
      single_le_sum (f := fun j ↦ u j^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    nlinarith only [hh,he,hZ]
  refine ⟨by simp [hu₀,hd₀],hz',fun i ↦ ?_⟩
  rw [← hu₀ i]
  exact hu' i

#print axioms factorial_upper
end
end KiwiLean.P6b.Spread
