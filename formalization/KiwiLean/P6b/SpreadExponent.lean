import KiwiLean.P6b.SpreadTaylor
import KiwiLean.P6b.SpreadStirling

/-! A moving-branch factorial expansion. The first variation depends only
on the small class; the second variation retains all square-root shifts. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p : ℝ} {H : ℝ → ℝ}

theorem first_variation (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : I → ℕ} {N : ℕ} (hn : 0 < N) (hs : ∑ i, m i = N) :
    (∑ i, residual N (m i) (branchMass t p i₀ i)) +
      (Real.log (smallMass t p) - Real.log (largeMass t p)) *
        ((m i₀:ℝ)-(N:ℝ)*smallMass t p) =
      (N:ℝ)*((∑ i, ((m i:ℝ)/N)*Real.log ((m i:ℝ)/N)) + H p) := by
  let a := largeMass t p
  let b := smallMass t p
  let n := (N:ℝ)
  let v := branchMass t p i₀
  let X (i : I) := (m i:ℝ)/n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨_,hv,_,he⟩ := branch_minimizer h ht hl hu i₀ hI
  have hz : ∑ i, (X i-v i) = 0 := by
    unfold X v
    rw [sum_sub_distrib,← sum_div,← Nat.cast_sum,hs,hv,div_self hn'.ne',sub_self]
  have hl' : ∑ i, (Real.log (v i)+1)*(X i-v i) =
      (Real.log b-Real.log a)*(X i₀-b) := by
    calc
      _ = ∑ i, ((Real.log a+1)*(X i-v i) + if i=i₀ then
          (Real.log b-Real.log a)*(X i₀-b) else 0) := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i=i₀
        · subst i
          simp [v,branchMass,b]
          ring
        · simp only [v,branchMass,ite_eq_right hi,a,add_zero]
      _ = _ := by rw [sum_add_distrib,← mul_sum,hz]; simp
  change (∑ i, n * (X i * Real.log (X i) -
    (v i * Real.log (v i) + (Real.log (v i)+1)*(X i-v i)))) +
    (Real.log b - Real.log a) * ((m i₀:ℝ)-n*b) =
    n*((∑ i, X i * Real.log (X i)) + H p)
  change -(∑ i, v i * Real.log (v i)) = H p at he
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,hl',← he]
  have hm : n*X i₀ = m i₀ := mul_div_cancel₀ _ hn'.ne'
  linear_combination -(Real.log b-Real.log a)*hm

theorem factorial_shift (i₀ : I) (hI : Fintype.card I = t+1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {m : ℕ → I → ℕ} {N : ℕ → ℕ} {x : ℕ → ℝ} {d : ℝ} (u : I → ℝ)
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hs : ∀ᶠ j in atTop, ∑ i, m j i = N j)
    (hd : Tendsto (fun j ↦ (m j i₀:ℝ)-(N j:ℝ)*smallMass t (x j)) atTop (𝓝 d))
    (hu' : ∀ i, Tendsto (fun j ↦ ((m j i:ℝ)-(N j:ℝ)*branchMass t (x j) i₀ i) /
      Real.sqrt (N j)) atTop (𝓝 (u i))) :
    Tendsto (fun j ↦ ((∏ i, ((m j i).factorial:ℝ)) / (N j).factorial) /
      normalizer (prefactor t) H ((t:ℝ)/2) (N j) (x j)) atTop
      (𝓝 (Real.exp ((∑ i, (u i)^2 / (2 * branchMass t p i₀ i)) +
        (Real.log (smallMass t p) - Real.log (largeMass t p))*d))) := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hc : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hb : Tendsto (fun j ↦ smallMass t (x j)) atTop (𝓝 (smallMass t p)) :=
    (hc.tendsto p).comp hx
  have ha : Tendsto (fun j ↦ largeMass t (x j)) atTop (𝓝 (largeMass t p)) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hv (i : I) : Tendsto (fun j ↦ branchMass t (x j) i₀ i) atTop
      (𝓝 (branchMass t p i₀ i)) := by
    by_cases hi : i=i₀
    · simpa [branchMass,hi] using hb
    · simpa only [branchMass,ite_eq_right hi] using ha
  have hp := (branch_minimizer h ht hl hu i₀ hI).1
  obtain ⟨hb',hba,_,_,_⟩ := mass_equations ht hl hu
  have hl' := ((hb.log hb'.ne').sub (ha.log (hb'.trans hba).ne')).mul hd
  have hr := tendsto_finsetSum univ (fun i _ ↦
    residual_limit (X := fun j ↦ (m j i:ℝ)) hn (hv i) (hp i) (hu' i))
  refine relative i₀ hI H ht hl hu hN hx hs
    (fun i ↦ mass_limit (X := fun j ↦ (m j i:ℝ)) hn (hv i) (hu' i)) ?_
  refine (hr.add hl').congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hs,
    hx.eventually_const_lt hl,hx.eventually_lt_const hu] with j hj h₁ h₂ h₃
  exact first_variation i₀ hI h ht h₂ h₃ hj h₁

#print axioms factorial_shift
end
end KiwiLean.P6b.Spread
