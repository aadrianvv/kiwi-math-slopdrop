import KiwiLean.P6b.TwoPartMaxima

/-! A rounding witness exists for every sufficiently large n, so that
the two maxima are eventually genuine, strictly positive, finite maxima. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts KiwiLean.P6b.Extremes Filter Topology Finset
open scoped Classical
noncomputable section

theorem le_maximum {s : Finset (ℕ × ℕ)} {z : ℕ × ℕ} (hz : z ∈ s)
    (f : ℕ × ℕ → ℝ) : f z ≤ maximum s f := by
  rw [maximum,dite_eq_left (show s.Nonempty from ⟨z,hz⟩)]
  exact Finset.le_sup' f hz

variable {p D Q : ℝ}

/-- The small class has size n−floor(n a_n), so the offset is the
rounding error in [0,1). Its complete bipartite graph has enough edges. -/
theorem baseline_candidate (hl : 1/2 < p) (hu : p < 1) (hD : 1 ≤ D) (hQ : 0 ≤ Q) :
    ∀ᶠ n in atTop, ∃ j, (0,j) ∈ candidates p D Q n ∧
      burden p n 0 j = 0 ∧ offset p n j ∈ Set.Ico 0 1 := by
  let a := fun n ↦ largeMass 1 (cap p n)
  let b := fun n ↦ smallMass 1 (cap p n)
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations (t := 1) le_rfl hlo hhi
  have ca : Continuous (largeMass 1) := by unfold largeMass massGap; fun_prop
  have cb : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have ha : Tendsto a atTop (𝓝 (largeMass 1 p)) := (ca.tendsto p).comp (cap_tendsto p)
  have hb' : Tendsto b atTop (𝓝 (smallMass 1 p)) := (cb.tendsto p).comp (cap_tendsto p)
  have hr := ((cap_tendsto p).eventually_const_lt hlo).and
    ((cap_tendsto p).eventually_lt_const hhi)
  have hm := eventual_moving 1 p a b ha hb' hb hba
    (hr.mono fun _ h ↦ (mass_equations (t := 1) le_rfl h.1 h.2).2.2.2)
  filter_upwards [eventually_gt_atTop 0,hm,hr] with n hn hn' hr'
  let j := small 1 n (a n)
  let m := big n (a n)
  obtain ⟨hp,hq,_,hs,_⟩ := mass_equations (t := 1) le_rfl hr'.1 hr'.2
  have hf : m ≤ n := by simpa only [one_mul] using fits n (hp.trans hq).le hp.le hs
  have hs' : m+j=n := by
    change m+(n-1*m)=n
    omega
  have hcost : 2*(((m*j:ℕ):ℝ))+(collision 1 n (a n):ℝ) = (n:ℝ)^2 := by
    have H : 2*(m*j)+collision 1 n (a n) = n^2 := by
      change 2*(m*j)+(1*m^2+j^2) = n^2
      exact (show 2*(m*j)+(1*m^2+j^2) = (m+j)^2 by ring).trans
        (congrArg (fun z : ℕ ↦ z^2) hs')
    exact_mod_cast H
  have hfit : (collision 1 n (a n):ℝ) ≤ p*(n:ℝ)^2+(1-p)*n := by
    have H := hn'.2.2.1
    rw [add_mul,show (1-p)/(n:ℝ)*(n:ℝ)^2 = (1-p)*n by field_simp] at H
    exact H
  have he : burden p n 0 j = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [burden,edgeDeficit_le_iff,show n-(0+j)=m by omega,Nat.add_zero,Nat.cast_choose_two]
    linarith only [hfit,hcost]
  have hoff : offset p n j ∈ Set.Ico 0 1 := by
    have H : (j:ℝ) = (n:ℝ)*b n + error n (a n) := by
      simpa only [Nat.cast_one,one_mul] using small_eq n (hp.trans hq).le hp.le hs
    change (j:ℝ) - (n:ℝ)*b n ∈ Set.Ico 0 1
    rw [H,add_sub_cancel_left]
    exact error_bounds n (hp.trans hq).le
  refine ⟨j,mem_candidates.mpr ⟨by simpa using hQ,show 0+j ≤ n by omega,?_,?_⟩,he,hoff⟩
  · exact ⟨le_trans (by norm_num) hoff.1,hoff.2.le.trans hD⟩
  · rw [he]
    exact hn'.1

theorem maxima_baseline (hl : 1/2 < p) (hu : p < 1) (hD : 1 ≤ D) (hQ : 0 ≤ Q) :
    ∀ᶠ n in atTop, (candidates p D Q n).Nonempty ∧
      Real.exp (-Real.log (largeMass 1 p/smallMass 1 p)) ≤ Mplus p D Q n ∧
      Real.exp (-Real.log (largeMass 1 p/smallMass 1 p)) ≤ Mminus p D Q n := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations (t := 1) le_rfl hlo hhi
  have hL := Real.log_pos ((one_lt_div hb).mpr hba)
  filter_upwards [baseline_candidate hl hu hD hQ] with n hn
  obtain ⟨j,hj,he,ho⟩ := hn
  have h₀ : Real.exp (-Real.log (largeMass 1 p/smallMass 1 p)) ≤
      exponential p 0 (offset p n j) := by
    rw [exponential,Real.exp_le_exp,Nat.cast_zero,mul_zero,add_zero]
    linarith only [mul_nonneg hL.le (sub_nonneg.mpr ho.2.le)]
  refine ⟨⟨_,hj⟩,?_,?_⟩
  · apply le_trans _ (le_maximum hj (fun z ↦ plusScore p n z.1 z.2 (burden p n z.1 z.2)))
    simpa [plusScore,he,plusFactor] using h₀
  · apply le_trans _ (le_maximum hj (fun z ↦ minusScore p n z.1 z.2 (burden p n z.1 z.2)))
    simpa [minusScore,he,minusCost] using h₀

#print axioms baseline_candidate
#print axioms maxima_baseline
end
end KiwiLean.P6b.TwoPart
