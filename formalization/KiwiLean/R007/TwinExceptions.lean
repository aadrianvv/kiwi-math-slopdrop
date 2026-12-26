import KiwiLean.R007.TwinSlope

/-! # The exceptional comparisons cost only one-partition tail probabilities -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Twin
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {n m H : ℕ} {a R B C : ℝ}

def bad (m : ℕ) (R a : ℝ) (u : atArea n) :=
  u.val.d < m ∨ lowWings m u.val ∉ typical (temperature_pos n) m R ∨ cost*(a/4) < slope u m

theorem bad_not {u : atArea n} (h : ¬bad m R a u) :
    m ≤ u.val.d ∧ lowWings m u.val ∈ typical (temperature_pos n) m R ∧
      slope u m ≤ cost*(a/4) := by simpa [bad] using h

theorem short_side (hn : 0 < n) (hm : (m:ℝ) ≤ Rate.available n)
    (ht : 2*reservePrice ≤ originalScale n * (boltzLaw (originalTilt n)).real (atArea n)) :
    freq n (fun u => u.val.d < m) ≤ shortCost n / reservePrice := by
  let q := originalTilt n
  have hh : (boltzLaw q).real (selected n (fun u => u.d < m)) ≤
      exp (-(continuumArea b/4)*temperature n) := by
    apply side_transfer
    intro d
    by_cases h : d < m
    · have hp := mul_pos cut_pos (temperature_pos n)
      exact (measureReal_mono (fun _ hz => hz.2)).trans (low_fibre_exp n d hn
        ((Nat.cast_le.mpr h.le).trans (hm.trans (half_le_self hp.le))))
    simp [h,(exp_pos _).le]
  rw [selected_mass] at hh
  have hf := freq_nonneg (n:=n) (fun u => u.val.d < m)
  change freq n (fun u => u.val.d < m) * _ ≤ _ at hh
  rw [le_div_iff₀ reserve_pos]
  have hc : reservePrice ≤ originalScale n * (boltzLaw q).real (atArea n) :=
    le_trans (by linarith [reserve_pos]) ht
  apply (mul_le_mul_of_nonneg_left hc hf).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (scale_pos_of_integer _).le

theorem bad_price (hb : fits n m B) (hc : 0 < C) (h : PriceAt n C)
    (hs : freq n (fun u => u.val.d < m) ≤ shortCost n / reservePrice)
    (hm : 0 < m) (ha : 0 ≤ a) (hu : a ≤ 1/2) (R : ℝ) :
    freq n (bad m R a) ≤ shortCost n / reservePrice +
      B*((pairLaw (originalTilt n) m).real (typical (temperature_pos n) m R)ᶜ + shortCost n) +
      C*exp (-((a/4)^2*m)) := by
  let E := typical (temperature_pos n) m R
  let S (u : atArea n) := cost*(a/4) < slope u m
  have hh (u : atArea n) : yes (bad m R a u) ≤
      yes (u.val.d < m) + yes (lowWings m u.val ∈ Eᶜ) + yes (S u) := by
    by_cases h' : bad m R a u
    · rw [yes_true h']
      have h1 := yes_nonneg (u.val.d < m)
      have h2 := yes_nonneg (lowWings m u.val ∈ Eᶜ)
      have h3 := yes_nonneg (S u)
      rcases h' with h'|h'|h'
      · linarith [yes_true h']
      · linarith [yes_true (show lowWings m u.val ∈ Eᶜ from h')]
      linarith [yes_true (show S u from h')]
    rw [yes_false h']
    exact add_nonneg (add_nonneg (yes_nonneg _) (yes_nonneg _)) (yes_nonneg _)
  have ht : freq n S ≤ C*exp (-((a/4)^2*m)) := by
    rw [freq,div_le_iff₀ (partCount_pos n),mul_right_comm C]
    exact slope_tail hc h m hm (by positivity) (by linarith)
  apply (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun u _ => hh u))
    (partCount_pos n).le).trans
  rw [sum_add_distrib,sum_add_distrib,add_div,add_div]
  exact add_le_add (add_le_add hs (hb Eᶜ)) ht

theorem twin_price (hm : 0 < m) (hh : H ≤ m) (ha : 0 ≤ a)
    (hr : 2*R ≤ cost*(a/4)*√(m:ℝ)) :
    let E := lowSurvival (temperature n) m H (cost*a*√(H:ℝ))
    (orderedProbability n).toReal ≤
      pairFreq n (fun u v => success E (lowWings m u.val) (lowWings m v.val)) +
        2*freq n (bad m R a) := by
  intro E
  let F (u v : atArea n) := success E (lowWings m u.val) (lowWings m v.val)
  have hz (u v : atArea n) : yes (codeDominates (u,v)) ≤
      yes (F u v) + (yes (bad m R a (flipAt n u)) + yes (bad m R a v)) := by
    by_cases hu : bad m R a (flipAt n u)
    · rw [yes_true hu]
      exact (yes_le_one _).trans (le_add_of_nonneg_of_le (yes_nonneg _)
        (le_add_of_nonneg_right (yes_nonneg _)))
    by_cases hv : bad m R a v
    · rw [yes_true hv]
      exact (yes_le_one _).trans (le_add_of_nonneg_of_le (yes_nonneg _)
        (le_add_of_nonneg_left (yes_nonneg _)))
    obtain ⟨hu₁,hu₂,hu₃⟩ := bad_not hu
    obtain ⟨hv₁,hv₂,hv₃⟩ := bad_not hv
    apply le_add_of_le_of_nonneg _ (add_nonneg (yes_nonneg _) (yes_nonneg _))
    apply yes_mono
    intro h
    exact success_of_dominance (u:=u) (v:=v) hm hh ha hr hu₁ hv₁ h
      ⟨hu₂.2,hu₂.1⟩ hv₂ hu₃ hv₃
  have he : (∑ z : atArea n × atArea n, yes (codeDominates z)) = (Nat.card (Ordered n):ℝ) := by
    change _ = (Nat.card {z : atArea n × atArea n // codeDominates z}:ℝ)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [ordered_fraction,←he,Fintype.sum_prod_type,pairFreq,freq]
  have hp := partCount_pos n
  apply (div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
    (fun u _ => sum_le_sum (s:=univ) fun v _ => hz u v)) (by positivity)).trans_eq
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,area_count_eq]
  rw [(flipAt n).sum_comp (fun u => yes (bad m R a u))]
  unfold F
  field_simp
  ring

#print axioms twin_price
end KiwiLean.R007.Switch.Low.Twin
