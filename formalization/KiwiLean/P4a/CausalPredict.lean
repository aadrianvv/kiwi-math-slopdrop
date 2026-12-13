import KiwiLean.P4a.StateReadout

/-! The triangular shift identities imply a measurable predictor, without
assuming absolute convergence of the forcing coefficients. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {s t : ℝ}

theorem coord_difference (f g : Causal) (s : ℝ) (ht : 0 ≤ t) (n : ℕ)
    (b c l : ℝ) (h : ∀ r > 0, f.pulse n (r+t) = c * g.pulse n r + b * impulse l r) :
    ⇑((cut s (f.load (s+t)) - c • g.load s) n) =ᵐ[volume]
      (fun r ↦ b * past (impulse l) s r) := by
  change ⇑(cut s (f.load (s+t)) n - c • g.coord s n) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (cut s (f.load (s+t)) n) (c • g.coord s n),
      cut_ae s (f.load (s+t)) n,Lp.coeFn_smul c (g.coord s n),
      f.coord_ae (s+t) n,g.coord_ae s n] with r hx hy hz hf hg
  rw [hx,Pi.sub_apply,hy,hz,Pi.smul_apply,smul_eq_mul,hg]
  by_cases hr : r < s
  · have hh := sub_pos.mpr hr
    rw [indicator_of_mem (show r ∈ Iio s from hr)]
    change f.coord (s+t) n r - _ = _
    rw [hf,past,past,past,show s+t-r=s-r+t by ring,
      indicator_of_mem (show s-r+t ∈ Ioi 0 from add_pos_of_pos_of_nonneg hh ht),
      indicator_of_mem (show s-r ∈ Ioi 0 from hh),indicator_of_mem (show s-r ∈ Ioi 0 from hh),
      h _ hh,add_sub_cancel_left]
  have hh : s-r ∉ Ioi 0 := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hr))
  rw [indicator_of_notMem (show r ∉ Iio s from hr),past,past,indicator_of_notMem hh,
    indicator_of_notMem hh,mul_zero,mul_zero,sub_zero]

def AllFast (u : ι → Causal) (k : ℕ → ι) (l : ℕ → ℝ) : Prop :=
  ∀ i j, (u (k i)).pulse j = if j = i then impulse (l j) else fun _ ↦ 0

theorem predict (u : ι → Causal) (k : ℕ → ι) (l : ℕ → ℝ) (hu : AllFast u k l)
    (f : Causal) (s : ℝ) (ht : 0 ≤ t) (i : ι) (c : ℝ) (b : ℕ → ℝ)
    (h : ∀ n r, 0 < r → f.pulse n (r+t) = c * (u i).pulse n r + b n * impulse (l n) r) :
    cut s (f.load (s+t)) ∈ readable J (state J u s) := by
  let z := cut s (f.load (s+t)) - c • (u i).load s
  have he (n : ℕ) : (lp.single 2 n (z n) : Driving) = b n • (u (k n)).load s := by
    apply lp.ext
    funext j
    rw [lp.coeFn_smul,Pi.smul_apply]
    apply Lp.ext
    have hg := (u (k n)).coord_ae s j
    rw [hu n j] at hg
    by_cases hj : j = n
    · subst j
      rw [lp.single_apply_self]
      simp only [ite_true] at hg
      exact (coord_difference f (u i) s ht n (b n) c (l n) (h n)).trans
        ((Lp.coeFn_smul (b n) ((u (k n)).coord s n)).trans (hg.const_smul _)).symm
    rw [lp.single_apply_ne _ _ _ hj]
    simp only [hj,ite_false] at hg
    refine (Lp.coeFn_zero _ _ _).trans ?_
    refine EventuallyEq.symm (((Lp.coeFn_smul (b n) ((u (k n)).coord s j)).trans
      (hg.const_smul _)).trans ?_)
    exact Eventually.of_forall fun r ↦ by simp [past,indicator]
  have hz : z ∈ readable J (state J u s) := by
    apply readable_of_modes
    intro n
    rw [he n]
    exact Submodule.smul_mem _ _ (readable_state J u s _)
  have he' := Submodule.add_mem _ hz (Submodule.smul_mem _ c (readable_state J u s i))
  simpa only [z,sub_add_cancel] using he'

#print axioms predict
end
end KiwiLean.P4a
