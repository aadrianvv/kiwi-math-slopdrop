import KiwiLean.P6b.BalancedParts
import KiwiLean.P6b.SpreadLimits
import KiwiLean.P6b.SpreadExponent

/-! A bounded small-class offset gives no quadratic correction when
all other classes remain balanced. In particular at zero limiting
offset their factorial ratio alone has limiting constant one. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

variable {t : ℕ} {p d : ℝ} {H : ℝ → ℝ} {N j : ℕ → ℕ} {x : ℕ → ℝ}

theorem balanced_shift (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) (hN : Tendsto N atTop atTop)
    (hx : Tendsto x atTop (𝓝 p))
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*smallMass t (x i)) atTop (𝓝 d)) :
    (∀ᶠ i in atTop, ∑ k, balanced t (N i) (j i) k = N i) ∧
    (∀ k, Tendsto (fun i ↦ balanced t (N i) (j i) k) atTop atTop) ∧
    Tendsto (fun i ↦ ((∏ k, ((balanced t (N i) (j i) k).factorial:ℝ)) / (N i).factorial) /
      normalizer (prefactor t) H ((t:ℝ)/2) (N i) (x i)) atTop
      (𝓝 (Real.exp ((Real.log (smallMass t p)-Real.log (largeMass t p))*d))) := by
  let n (i : ℕ) := (N i:ℝ)
  let a (i : ℕ) := largeMass t (x i)
  let b (i : ℕ) := smallMass t (x i)
  let q (i : ℕ) := (N i-j i)/t
  let r (i : ℕ) := (N i-j i)%t
  let m (i : ℕ) := balanced t (N i) (j i)
  let k₀ := Fin.last t
  obtain ⟨hb₀,hba,_,hs₀,_⟩ := mass_equations ht hl hu
  have ha₀ := hb₀.trans hba
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hlt : smallMass t p < 1 := by linarith only [hs₀,mul_pos ht' ha₀]
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hn' := Real.tendsto_sqrt_atTop.comp hn
  have ha : Tendsto a atTop (𝓝 (largeMass t p)) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hc : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hb : Tendsto b atTop (𝓝 (smallMass t p)) := (hc.tendsto p).comp hx
  have hj : Tendsto (fun i ↦ (j i:ℝ)/n i) atTop (𝓝 (smallMass t p)) :=
    mass_limit (X := fun i ↦ (j i:ℝ)) hn hb (hd.div_atTop hn')
  have hj' : ∀ᶠ i in atTop, j i ≤ N i := by
    filter_upwards [hj.eventually_lt_const hlt,hn.eventually (eventually_gt_atTop 0)]
      with i hi hp
    exact Nat.cast_le.mp ((div_lt_one hp).mp hi).le
  have he : ∀ᶠ i in atTop, t*q i+r i+j i = N i := by
    filter_upwards [hj'] with i hi
    exact (congrArg (· + j i) (Nat.div_add_mod (N i-j i) t)).trans (Nat.sub_add_cancel hi)
  have hm : ∀ᶠ i in atTop, (t:ℝ)*a i+b i = 1 := by
    filter_upwards [hx.eventually_const_lt hl,hx.eventually_lt_const hu] with i h₁ h₂
    exact (mass_equations ht h₁ h₂).2.2.2.1
  have hq := (split_limits ht hN he (fun i ↦ Nat.mod_lt _ ht) hm hd).1
  have hs : ∀ᶠ i in atTop, ∑ k, m i k = N i := hj'.mono fun _ z ↦ balanced_sum ht z
  have hshift (k : Fin (t+1)) :
      Tendsto (fun i ↦ ((m i k:ℝ)-n i*branchMass t (x i) k₀ k)/Real.sqrt (n i))
        atTop (𝓝 0) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · simpa [k₀,m,balanced,branchMass,n] using hd.div_atTop hn'
    let R (i : ℕ) := if k.val < r i then (1:ℕ) else 0
    have hr : Tendsto (fun i ↦ (R i:ℝ)/Real.sqrt (n i)) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ by positivity) (fun i ↦ ?_) (hn'.const_div_atTop (1:ℝ))
      exact div_le_div_of_nonneg_right (by unfold R; split <;> simp) (Real.sqrt_nonneg _)
    have hh := hq.add hr
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards with i
    simp [m,balanced,even,k₀,branchMass,q,n,r,R,a]
    ring
  refine ⟨hs,?_,?_⟩
  · intro k
    have hv : Tendsto (fun i ↦ branchMass t (x i) k₀ k) atTop
        (𝓝 (branchMass t p k₀ k)) := by
      by_cases hk : k=k₀
      · simpa [hk,branchMass] using hb
      · simpa [hk,branchMass] using ha
    have hpos := (branch_minimizer h ht hl hu k₀ (Fintype.card_fin _)).1 k
    exact size_growth hN hpos (mass_limit (X := fun i ↦ (m i k:ℝ)) hn hv (hshift k))
  · have hdj : Tendsto (fun i ↦ (m i k₀:ℝ)-n i*b i) atTop (𝓝 d) := by
      simpa only [k₀,m,balanced,Fin.snoc_last] using hd
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sum_const_zero,zero_add] using
      factorial_shift k₀ (Fintype.card_fin _) h ht hl hu (fun _ ↦ 0) hN hx hs hdj hshift

#print axioms balanced_shift
end
end KiwiLean.P6b.Spread
