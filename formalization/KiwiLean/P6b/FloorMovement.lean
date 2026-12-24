import KiwiLean.P6b.CompleteProfile
import KiwiLean.P6b.FloorParts

/-! Move the branch normalizer from a prescribed target to its rounded
equal-large-class density, retaining the exact fractional phase. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

def roundedDensity (t n : ℕ) (x : ℝ) :=
  (collision t n (largeMass t x):ℝ) / (n:ℝ)^2

variable {H : ℝ → ℝ} {t : ℕ} {p γ : ℝ} {N : ℕ → ℕ} {x : ℕ → ℝ}

theorem floor_movement (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hf : Tendsto (fun j ↦ Int.fract ((N j:ℝ) * largeMass t (x j))) atTop (𝓝 γ)) :
    Tendsto (fun j ↦ roundedDensity t (N j) (x j)) atTop (𝓝 p) ∧
    Tendsto (fun j ↦ normalizer (prefactor t) H ((t:ℝ)/2) (N j) (roundedDensity t (N j) (x j)) /
      normalizer (prefactor t) H ((t:ℝ)/2) (N j) (x j)) atTop
      (𝓝 ((smallMass t p / largeMass t p)^((t:ℝ)*γ))) := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  let n (j : ℕ) := (N j:ℝ)
  let a (j : ℕ) := largeMass t (x j)
  let b (j : ℕ) := smallMass t (x j)
  let y (j : ℕ) := roundedDensity t (N j) (x j)
  let e (j : ℕ) := error (N j) (a j)
  let r (j : ℕ) := n j * ((t:ℝ)*(a j-b j)*e j) - ((t:ℝ)*((t:ℝ)+1)/2)*(e j)^2
  let z := (t:ℝ)*(largeMass t p-smallMass t p)*γ
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hna := hN.eventually (eventually_gt_atTop 0)
  have hc : Continuous (smallMass t) := by
    unfold smallMass largeMass massGap
    fun_prop
  have hA : Tendsto a atTop (𝓝 (largeMass t p)) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hB : Tendsto b atTop (𝓝 (smallMass t p)) := (hc.tendsto p).comp hx
  have he : Tendsto e atTop (𝓝 γ) := by
    refine hf.congr' ?_
    filter_upwards [hA.eventually_const_lt ha] with j hj
    have hpos : 0 ≤ (N j:ℝ) * largeMass t (x j) := mul_nonneg (Nat.cast_nonneg _) hj.le
    rw [Int.fract,← Int.natCast_floor_eq_floor hpos,Int.cast_natCast]
    rfl
  have hr : Tendsto (fun j ↦ r j / n j) atTop (𝓝 z) := by
    have hmain := (((hA.sub hB).const_mul (t:ℝ)).mul he)
    have hrem := ((he.pow 2).const_mul ((t:ℝ)*((t:ℝ)+1)/2)).div_atTop hn
    have hh := hmain.sub hrem
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    dsimp only [r]
    rw [sub_div,mul_div_cancel_left₀ _ hj.ne']
  have hstep : ∀ᶠ j in atTop, (n j-0)^2*y j + 2*r j = (n j)^2*x j + 0 := by
    filter_upwards [hna,hx.eventually (lt_mem_nhds hl),hx.eventually (gt_mem_nhds hu)]
      with j hj h₁ h₂
    obtain ⟨hb',hba',_,hm,hq⟩ := mass_equations ht h₁ h₂
    have hn' : 0 < (N j:ℝ) := Nat.cast_pos.mpr hj
    dsimp only [y,roundedDensity,r,a,b,e,n]
    rw [sub_zero,mul_div_cancel₀ _ (pow_pos hn' 2).ne',
      collision_exact _ (hb'.trans hba').le hb'.le hm hq]
    ring
  have hd₀ : ∀ᶠ _j : ℕ in atTop, (0:ℝ) ≤ 0 := Eventually.of_forall (fun _ ↦ le_rfl)
  have hd₄ : ∀ᶠ _j : ℕ in atTop, (0:ℝ) ≤ 4 := Eventually.of_forall (fun _ ↦ by norm_num)
  refine ⟨(step_limits (c := 0) (d := fun _ ↦ 0) (y := y) hn hx hr hd₀ hd₄ hstep).1,?_⟩
  have hlim := normalizer_limit (α := (t:ℝ)/2) (c := 0) (d := fun _ ↦ 0) (y := y)
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu).ne'
    (profile_strict h ht hl hu) hn hx hr hd₀ hd₄ hstep
  have hinv := hlim.inv₀ (Real.exp_ne_zero _)
  have hid : (Real.exp (-(0:ℝ)*H p + (2*0*p-2*z)*entropySlope t p))⁻¹ =
      (smallMass t p / largeMass t p)^((t:ℝ)*γ) := by
    rw [← Real.exp_neg,Real.rpow_def_of_pos (div_pos hb ha),Real.log_div hb.ne' ha.ne']
    congr 1
    unfold entropySlope z
    have hd := (sub_pos.mpr hba).ne'
    field_simp
    ring
  rw [hid] at hinv
  simpa only [inv_div,sub_zero] using hinv

#print axioms floor_movement
end
end KiwiLean.P6b.Deletion
