import KiwiLean.P6b.SpreadDefect
import KiwiLean.P6b.SpreadCompact
import KiwiLean.P6b.SpreadPositive

/-! No boundedness of the offset is assumed. The finite energy
inequalities and a positive normalized factorial ratio force it. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p Z ε : ℝ} {H : ℝ → ℝ}
  {N : ℕ → ℕ} {x z : ℕ → ℝ} {m : ℕ → I → ℕ}

def weightRatio (t : ℕ) (H : ℝ → ℝ) (N : ℕ) (x : ℝ) (m : I → ℕ) :=
  ((∏ i, ((m i).factorial:ℝ)) / N.factorial) /
    normalizer (prefactor t) H ((t:ℝ)/2) N x

private theorem floor_exists {a b : ℝ} (hb : 0 < b) (ha : b < a)
    (hg : 0 < Real.log (a/b)-(a-b)/a) :
    ∃ L, 0 < L ∧ L < a ∧ 0 < coefficient a b L (b/2) 0 := by
  have ha' := hb.trans ha
  have hc : ContinuousAt (fun L ↦ coefficient a b L (b/2) 0) a := by
    unfold coefficient
    fun_prop (disch := positivity)
  have he : 0 < coefficient a b a (b/2) 0 := by
    rw [Real.log_div ha'.ne' hb.ne'] at hg
    simpa [coefficient] using hg
  have hlt : ∀ᶠ L in 𝓝[<] a, L < a := self_mem_nhdsWithin
  have hp := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a))).eventually_const_lt he
  have h₀ : ∀ᶠ L in 𝓝[<] a, 0 < L := nhdsWithin_le_nhds (lt_mem_nhds ha')
  exact (h₀.and (hlt.and hp)).exists

theorem energetic (i₀ : I) (hI : Fintype.card I = t+1)
    (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)))
    (hε : 0 < ε) (hw : ∀ᶠ j in atTop, ε ≤ weightRatio t H (N j) (x j) (m j)) :
    ∀ᶠ j in atTop, Real.log (ε/2) ≤ freeEnergy H (N j) (x j) (m j) := by
  have hr := residual_ratio i₀ hI H ht hl hu hN hx hs hm
  filter_upwards [hw,hr.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with j hj hr'
  have he := (div_lt_iff₀ (Real.exp_pos _)).mp hr'
  have hh : ε/2 ≤ Real.exp (freeEnergy H (N j) (x j) (m j)) := by
    have hh' := hj.trans he.le
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact hh')
  exact (Real.log_le_iff_le_exp (half_pos hε)).mpr hh

set_option maxHeartbeats 600000 in
theorem coercive (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hg : 0 < gamma t p)
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p)) (hz : Tendsto z atTop (𝓝 Z))
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)))
    (hc : ∀ᶠ j in atTop, (∑ i, (m j i:ℝ)^2) + 2*(N j:ℝ)*z j ≤ x j*(N j:ℝ)^2)
    (hε : 0 < ε) (hw : ∀ᶠ j in atTop, ε ≤ weightRatio t H (N j) (x j) (m j)) :
    ∃ (φ : ℕ → ℕ) (d : ℝ) (u : I → ℝ), StrictMono φ ∧
      Tendsto (fun j ↦ deviation t (N (φ j)) (x (φ j)) (m (φ j)) i₀) atTop (𝓝 d) ∧
      (∀ i, Tendsto (fun j ↦ shift (N (φ j)) (m (φ j)) (branchMass t (x (φ j)) i₀) i)
        atTop (𝓝 (u i))) ∧
      (∑ i, u i^2)+2*Z ≤ 2*(largeMass t p-smallMass t p)*d := by
  let a := largeMass t p
  let b := smallMass t p
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  obtain ⟨L,hL,hLa,hg'⟩ := floor_exists hb hba hg
  have ha' : Tendsto (fun j ↦ largeMass t (x j)) atTop (𝓝 a) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hcont : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hb' : Tendsto (fun j ↦ smallMass t (x j)) atTop (𝓝 b) := (hcont.tendsto p).comp hx
  have h₀ : Tendsto (fun j ↦ (m j i₀:ℝ)/N j) atTop (𝓝 b) := by
    simpa [branchMass] using hm i₀
  let C (j : ℕ) := coefficient (largeMass t (x j)) (smallMass t (x j)) L (b/2)
    ((m j i₀:ℝ)/N j-smallMass t (x j))
  have hC : Tendsto C atTop (𝓝 (coefficient a b L (b/2) 0)) := by
    have h₁ := (ha'.log (hb.trans hba).ne').sub (hb'.log hb.ne')
    have h₂ := (ha'.sub hb').div_const L
    have h₃ := (h₀.sub hb').div_const (2*(b/2))
    rw [sub_self] at h₃
    exact (h₁.sub h₂).sub h₃
  have hlarge : ∀ᶠ j in atTop, ∀ i, i ≠ i₀ → L ≤ (m j i:ℝ)/N j := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i=i₀
    · exact Eventually.of_forall fun _ hne ↦ (hne hi).elim
    have hi' : Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 a) := by
      simpa [branchMass,hi] using hm i
    exact (hi'.eventually_const_lt hLa).mono fun _ hj _ ↦ hj.le
  let B (j : ℕ) := -Real.log (ε/2)-z j/L
  have hB : Tendsto B atTop (𝓝 (-Real.log (ε/2)-Z/L)) :=
    tendsto_const_nhds.sub (hz.div_const L)
  have hn := hN.eventually (eventually_gt_atTop 0)
  have hx₁ := hx.eventually_const_lt hl
  have hx₂ := hx.eventually_lt_const hu
  refine defect_compact (U := fun j ↦ deviation t (N j) (x j) (m j) i₀)
    (w := fun j ↦ shift (N j) (m j) (branchMass t (x j) i₀))
    (sub_pos.mpr hba) hg' (ha'.sub hb') hz hB hC ?_ ?_
  · filter_upwards [hn,hx₁,hx₂,hs,hc] with j hj h₁ h₂ h₃ h₄
    exact shift_energy i₀ hI h ht h₁ h₂ hj h₃ h₄
  · filter_upwards [hn,hx₁,hx₂,hs,hc,hlarge,ha'.eventually_const_lt hLa,
      hb'.eventually_const_lt (half_lt_self hb),h₀.eventually_const_lt (half_lt_self hb),
      energetic i₀ hI ht hl hu hN hx hs hm hε hw] with j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    have he := defect_gap i₀ hI h ht h₁ h₂ hj h₃ h₄ hL h₆.le h₅ (half_pos hb) h₇.le h₈.le
    dsimp only [B,C,b]
    linarith only [he,h₉]

#print axioms coercive
end
end KiwiLean.P6b.Spread
