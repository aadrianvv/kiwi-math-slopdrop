import KiwiLean.P6b.EntropyCoercivity
import KiwiLean.P6b.BranchStability

/-! P6b §4: an entropy deficit o(1/n) forces the small class to lie
above its target by o(1/n). No Taylor expansion or summable error
estimate is required. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

/-- Choose a fixed lower bound near the large mass for which
the linear term still dominates the quadratic losses. -/
theorem entropy_coefficient_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ L : ℝ, 0 < L ∧ L < a ∧ 0 < Real.log a-Real.log b-(a-b)/L := by
  have ha := hb.trans hba
  have hlog := sub_pos.mpr (Real.strictMonoOn_log hb ha hba)
  have he := Real.log_lt_sub_one_of_pos (div_pos hb ha)
    (by intro h; exact hba.ne ((div_eq_iff ha.ne').mp h |>.trans (one_mul a)))
  rw [Real.log_div hb.ne' ha.ne'] at he
  have h₁ : (a-b)/(Real.log a-Real.log b) < a := by
    apply (div_lt_iff₀ hlog).mpr
    have hh := (lt_div_iff₀ ha).mp (show Real.log b-Real.log a+1 < b/a by linarith only [he])
    linarith only [hh]
  obtain ⟨L,hL,hLa⟩ := exists_between h₁
  have hL' := (div_pos (sub_pos.mpr hba) hlog).trans hL
  refine ⟨L,hL',hLa,sub_pos.mpr ((div_lt_iff₀ hL').mpr ?_)⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hlog).mp hL

theorem small_displacement_of_gap
    {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p : ℝ} {H : ℝ → ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (x : ℕ → I → ℝ) (n : ℕ → ℕ) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p))
    (hx : ∀ i, Tendsto (fun j ↦ x j i) atTop (𝓝 (branchMass t p i₀ i)))
    (hs : ∀ᶠ j in atTop, ∑ i, x j i = 1)
    (hc : ∀ᶠ j in atTop, ∑ i, x j i ^ 2 ≤ q j)
    (hgap : Tendsto (fun j ↦ (n j : ℝ) *
      (-(∑ i, x j i * Real.log (x j i)) - H (q j))) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, 0 ≤ x j i₀-smallMass t (q j)) ∧
    Tendsto (fun j ↦ (n j : ℝ)*(x j i₀-smallMass t (q j))) atTop (𝓝 0) := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  obtain ⟨L,hL,hLa,hg⟩ := entropy_coefficient_pos hb hba
  let l := smallMass t p/2
  have hl' : 0 < l := half_pos hb
  have hlb : l < smallMass t p := half_lt_self hb
  let a := fun j ↦ largeMass t (q j)
  let b := fun j ↦ smallMass t (q j)
  let u := fun j ↦ x j i₀-b j
  let D := fun j ↦ Real.log (a j)-Real.log (b j)-(a j-b j)/L-u j/(2*l)
  let D₀ := Real.log (largeMass t p)-Real.log (smallMass t p)-
    (largeMass t p-smallMass t p)/L
  have hA : Tendsto a atTop (𝓝 (largeMass t p)) := by
    have hcont : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
    exact hcont.continuousAt.tendsto.comp hq
  have hB : Tendsto b atTop (𝓝 (smallMass t p)) := by
    have hcont : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
    exact hcont.continuousAt.tendsto.comp hq
  have hU : Tendsto u atTop (𝓝 0) := by
    have hh := (hx i₀).sub hB
    rw [show branchMass t p i₀ i₀ = smallMass t p by simp [branchMass],sub_self] at hh
    exact hh
  have hD : Tendsto D atTop (𝓝 D₀) := by
    have h₁ : Tendsto (fun j ↦ Real.log (a j)) atTop (𝓝 (Real.log (largeMass t p))) :=
      (Real.continuousAt_log ha.ne').tendsto.comp hA
    have h₂ : Tendsto (fun j ↦ Real.log (b j)) atTop (𝓝 (Real.log (smallMass t p))) :=
      (Real.continuousAt_log hb.ne').tendsto.comp hB
    have hh := ((h₁.sub h₂).sub ((hA.sub hB).div_const L)).sub (hU.div_const (2*l))
    rw [zero_div,sub_zero] at hh
    exact hh
  have hlarge : ∀ᶠ j in atTop, ∀ i, i ≠ i₀ → L ≤ x j i := by
    refine eventually_all.mpr ?_
    intro i
    by_cases hi : i = i₀
    · exact Eventually.of_forall (fun _ hne ↦ (hne hi).elim)
    have hgt : L < branchMass t p i₀ i := by rw [branchMass,ite_eq_right hi]; exact hLa
    filter_upwards [(hx i).eventually (lt_mem_nhds hgt)] with j hj
    exact fun _ ↦ hj.le
  have hbound : ∀ᶠ j in atTop, 0 ≤ u j ∧ (n j : ℝ)*u j*D j ≤
      (n j : ℝ)*(-(∑ i, x j i*Real.log (x j i))-H (q j)) := by
    filter_upwards [hq.eventually (lt_mem_nhds hl),hq.eventually (gt_mem_nhds hu),
      hA.eventually (lt_mem_nhds hLa),hB.eventually (lt_mem_nhds hlb),hlarge,hs,hc]
      with j hjl hju ha' hb' hx' hs' hc'
    obtain ⟨_,hba',_,hm',hq'⟩ := mass_equations ht hjl hju
    obtain ⟨hu',he⟩ := entropy_gap_linear (x j) i₀ hI hba' hm' hs' (hc'.trans_eq hq'.symm)
      hL ha'.le hx' hl' hb'.le
    refine ⟨hu',?_⟩
    rw [profile_on_branch h ht hjl hju,sub_neg_eq_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  have hlim := hgap.div hD (show D₀ ≠ 0 from hg.ne')
  rw [zero_div] at hlim
  refine ⟨hbound.mono (fun _ h ↦ h.1),squeeze_zero' ?_ ?_ hlim⟩
  · exact hbound.mono (fun _ h ↦ mul_nonneg (Nat.cast_nonneg _) h.1)
  · filter_upwards [hbound,hD.eventually (lt_mem_nhds hg)] with j hj hk
    exact (le_div_iff₀ hk).mpr hj.2

#print axioms entropy_coefficient_pos
#print axioms small_displacement_of_gap
end
end KiwiLean.P6b
