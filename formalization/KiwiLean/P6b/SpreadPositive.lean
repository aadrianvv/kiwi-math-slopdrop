import KiwiLean.P6b.SpreadLimits
import KiwiLean.P6b.SpreadExponent

/-! Any limiting positive integer offset in the small class, with at
least two large classes. The size of the offset need not be below one. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

def gamma (t : ℕ) (p : ℝ) :=
  Real.log (largeMass t p / smallMass t p) - (largeMass t p-smallMass t p)/largeMass t p

variable {s : ℕ} {p d : ℝ} {H : ℝ → ℝ} {N j : ℕ → ℕ} {x : ℕ → ℝ}

private theorem exponent {u : ℝ} (hb : 0 < smallMass (s+2) p)
    (hba : smallMass (s+2) p < largeMass (s+2) p)
    (hu : u^2 = (largeMass (s+2) p-smallMass (s+2) p)*d) :
    (∑ i, (blocks s 0 u (-u) 0 i)^2 / (2 * branchMass (s+2) p (Fin.last (s+2)) i)) +
      (Real.log (smallMass (s+2) p)-Real.log (largeMass (s+2) p))*d =
      -(gamma (s+2) p)*d := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp [blocks,branchMass,gamma,Real.log_div (hb.trans hba).ne' hb.ne',hu]
  ring

set_option maxHeartbeats 800000 in
private theorem positive_aux (h : Scalar.Profile H)
    (hl : 1/(((s+2:ℕ):ℝ)+1) < p) (hu : p < 1/((s+2:ℕ):ℝ))
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*smallMass (s+2) (x i)) atTop (𝓝 d))
    (hd' : 0 < d) :
    ∃ m : ℕ → Fin (s+2+1) → ℕ, (∀ i, m i (Fin.last (s+2)) = j i) ∧
      (∀ᶠ i in atTop, ∑ k, m i k = N i ∧
        ((∑ k, (m i k)^2 : ℕ):ℝ) ≤ x i*(N i:ℝ)^2) ∧
      Tendsto (fun i ↦ ((∏ k, ((m i k).factorial:ℝ)) / (N i).factorial) /
        normalizer (prefactor (s+2)) H (((s+2:ℕ):ℝ)/2) (N i) (x i)) atTop
        (𝓝 (Real.exp (-(gamma (s+2) p)*d))) := by
  let t := s+2
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  let n (i : ℕ) := (N i:ℝ)
  let a (i : ℕ) := largeMass t (x i)
  let b (i : ℕ) := smallMass t (x i)
  let q (i : ℕ) := (N i-j i)/t
  let r (i : ℕ) := (N i-j i)%t
  let c (i : ℕ) := cash s (n i) (a i) (b i) ((q i:ℝ)-n i*a i) (r i) ((j i:ℝ)-n i*b i)
  let ℓ (i : ℕ) := transfer (n i) (c i)
  let m (i : ℕ) := parts s (q i) (r i) (j i) (ℓ i)
  obtain ⟨hb₀,hba,_,hs₀,_⟩ := mass_equations (t := t) ht hl hu
  have ha₀ := hb₀.trans hba
  have hlt : smallMass t p < 1 := by linarith only [hs₀,mul_pos ht' ha₀]
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have ha : Tendsto a atTop (𝓝 (largeMass t p)) :=
    (largeMass_strict ht hl).hasDerivAt.continuousAt.tendsto.comp hx
  have hc : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hb : Tendsto b atTop (𝓝 (smallMass t p)) := (hc.tendsto p).comp hx
  have hj : Tendsto (fun i ↦ (j i:ℝ)/n i) atTop (𝓝 (smallMass t p)) :=
    mass_limit (X := fun i ↦ (j i:ℝ)) hn hb (hd.div_atTop (Real.tendsto_sqrt_atTop.comp hn))
  have he : ∀ᶠ i in atTop, t*q i+r i+j i = N i := by
    filter_upwards [hj.eventually_lt_const hlt,hn.eventually (eventually_gt_atTop 0)]
      with i hi hp
    have hj' : j i ≤ N i := Nat.cast_le.mp ((div_lt_one hp).mp hi).le
    exact (congrArg (· + j i) (Nat.div_add_mod (N i-j i) t)).trans (Nat.sub_add_cancel hj')
  have hm : ∀ᶠ i in atTop, (t:ℝ)*a i+b i = 1 ∧ (t:ℝ)*(a i)^2+(b i)^2 = x i := by
    filter_upwards [hx.eventually_const_lt hl,hx.eventually_lt_const hu] with i h₁ h₂
    exact (mass_equations ht h₁ h₂).2.2.2
  obtain ⟨hq,hr⟩ := split_limits ht hN he (fun i ↦ Nat.mod_lt _ ht)
    (hm.mono (fun _ z ↦ z.1)) hd
  let U := (largeMass t p - smallMass t p)*d
  have hU : 0 < U := mul_pos (sub_pos.mpr hba) hd'
  have hc' : Tendsto c atTop (𝓝 U) := cash_limit s hN ha hb hd hq hr
  have hℓ : Tendsto (fun i ↦ (ℓ i:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt U)) :=
    transfer_limit hn hc'
  have hf := fits_eventually (r := r) hN ha ha₀ hq hℓ
  have hmj (i : ℕ) : m i (Fin.last (s+2)) = j i := by simp [m,parts,blocks]
  have hfit : ∀ᶠ i in atTop, ∑ k, m i k = N i ∧
      ((∑ k, (m i k)^2 : ℕ):ℝ) ≤ x i*(N i:ℝ)^2 := by
    filter_upwards [he,hf,hm,hc'.eventually_const_lt hU,hN.eventually (eventually_gt_atTop 0)]
      with i he' hf' hm' hc'' hn'
    exact ⟨parts_sum he' hf',parts_collision hn' he' hf' hm'.1 hm'.2
      (transfer_sq (Nat.cast_nonneg _) hc''.le)⟩
  refine ⟨m,hmj,hfit,?_⟩
  have hdj : Tendsto (fun i ↦ (m i (Fin.last t):ℝ)-(N i:ℝ)*b i) atTop (𝓝 d) := by
    simpa only [t,hmj] using hd
  rw [← exponent hb₀ hba (Real.sq_sqrt hU.le)]
  exact factorial_shift (Fin.last t) (Fintype.card_fin _) h ht hl hu _ hN hx
    (hfit.mono (fun _ z ↦ z.1)) hdj (shifts s hN hd hq hr hℓ hf)

theorem positive {t : ℕ} (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*smallMass t (x i)) atTop (𝓝 d))
    (hd' : 0 < d) :
    ∃ m : ℕ → Fin (t+1) → ℕ, (∀ i, m i (Fin.last t) = j i) ∧
      (∀ᶠ i in atTop, ∑ k, m i k = N i ∧
        ((∑ k, (m i k)^2 : ℕ):ℝ) ≤ x i*(N i:ℝ)^2) ∧
      Tendsto (fun i ↦ ((∏ k, ((m i k).factorial:ℝ)) / (N i).factorial) /
        normalizer (prefactor t) H ((t:ℝ)/2) (N i) (x i)) atTop
        (𝓝 (Real.exp (-(gamma t p)*d))) := by
  obtain ⟨s,rfl⟩ : ∃ s, t = s+2 := ⟨t-2,by omega⟩
  exact positive_aux h hl hu hN hx hd hd'

#print axioms positive
end
end KiwiLean.P6b.Spread
