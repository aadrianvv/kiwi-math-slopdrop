import KiwiLean.R404.Dec23ComplementaryRhombi
import KiwiLean.R404.Dec23NolinOneScalePhysical
import KiwiLean.R404.Dec23NolinSingleHexLower

/-! No separately assumed negative-time GPS crossing seed, exponential
decay, or lower characteristic-length product. Nolin (3.1), Theorem 2
and the *upper* half of Proposition 32 (7.13), with a critical single-hex (DGLZ)
four-arm lower bound, yield a real finite-size seed at the required
Euclidean scale. The published priors themselves remain explicit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

/-- Only the eventual lower order of single-hex alternating arms in the
physical Euclidean center-to-disk-exit convention. It imposes no sharp
coefficient and no upper estimate. -/
def CriticalSingleHexLower:Prop:=∃a:ℝ,0<a ∧ ∀ᶠ n:ℕ in atTop,
  a≤Clock.weight (Clock.diskExit (2*(n:ℝ)))*(n:ℝ)^(5/4:ℝ)

theorem ordered_lower_of_single_hex_order (raw:CriticalSingleHexLower):
    ∃a:ℝ,0<a ∧ ∀ᶠ n:ℕ in atTop,a≤weight critical alternatingFour 0 n*(n:ℝ)^(5/4:ℝ):=by
  obtain ⟨a,ap,law⟩:=raw
  refine ⟨a,ap,?_⟩
  filter_upwards [law,eventually_ge_atTop (2:ℕ)] with n bounds n2
  exact bounds.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ:=siteLaw critical) (single_disk_subset_alternating_word n2) (measure_ne_top _ _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The subcritical minority square actually fails (Nolin (3.1)), and at its
first failure only the upper Kesten product is needed (Proposition 32 (7.13)).
No bound on any parameter separated from the critical value is requested. -/
def UpperAtFirstFailure (ε:ℝ):Prop:=∃u G:ℝ,0<u ∧ 0<G ∧
  ∀p:Icc (0:ℝ) 1,p≠critical→|(p:ℝ)-(critical:ℝ)|≤u→
    (∃n:ℕ,below ε p n) ∧ |(p:ℝ)-(critical:ℝ)| *(crossingLength ε p:ℝ)^2*
      weight critical alternatingFour 0 (crossingLength ε p)≤G

theorem near_easy_from_square_failure (four:CriticalSingleHexLower) (rsw:HighMajorityRSW2)
    (product:∀ε:ℝ,0<ε→ε<1/2→UpperAtFirstFailure ε):NearEasySeed:=by
  have ep:0<exp (-1)/81:=by positivity
  obtain ⟨ε,e0,e1,aspect⟩:=failed_square_controls_easy rsw ep
  obtain ⟨u,G,up,Gp,prod⟩:=product ε e0 e1
  obtain ⟨a,ap,ord⟩:=ordered_lower_of_single_hex_order four
  obtain ⟨N,high⟩:=eventually_atTop.mp ord
  let k:=max ((N:ℝ)+1) ((G/a)^(4/3:ℝ)+1)
  have kp:0<k:=(by positivity:0<(N:ℝ)+1).trans_le (le_max_left _ _)
  refine ⟨u,k,up,kp,?_⟩
  intro p pc gap
  let n:=crossingLength ε p
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun z=>pc (Subtype.ext z)))
  have rr:1≤referenceRadius p:=referenceRadius_ge_one p (fun z=>pc (Subtype.ext z))
  obtain ⟨ex,upper⟩:=prod p pc gap
  have failed:below ε p n:=by
    simp only [n,crossingLength,dite_eq_left ex]
    exact Nat.find_spec ex
  have np:0<(n:ℝ):=Nat.cast_pos.mpr failed.1
  refine ⟨n,failed.1,?_,?_⟩
  · by_cases large:N≤n
    · have h:=high n large
      have split:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2:=by
        rw [←Real.rpow_add np,show (5/4:ℝ)+3/4=2 by norm_num,Real.rpow_two]
      have kprod:a*(δ*(n:ℝ)^(3/4:ℝ))≤G:=calc
        _ ≤ (weight critical alternatingFour 0 n*(n:ℝ)^(5/4:ℝ))*(δ*(n:ℝ)^(3/4:ℝ)):=
          mul_le_mul_of_nonneg_right h (mul_nonneg dp.le (Real.rpow_nonneg np.le _))
        _ = δ*(n:ℝ)^2*weight critical alternatingFour 0 n:=by rw [←split];ring
        _ ≤ _:=upper
      have frac:(n:ℝ)^(3/4:ℝ)≤(G/a)/δ:=by
        apply (le_div_iff₀ dp).mpr
        apply (le_div_iff₀ ap).mpr
        nlinarith only [kprod]
      have bound:=Real.rpow_le_rpow (Real.rpow_nonneg np.le _) frac (by norm_num:(0:ℝ)≤4/3)
      rw [←Real.rpow_mul np.le,show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one,Real.div_rpow (div_pos Gp ap).le dp.le,div_eq_mul_inv,←Real.rpow_neg dp.le] at bound
      change (n:ℝ)≤(G/a)^(4/3:ℝ)*referenceRadius p at bound
      calc _ ≤ (G/a)^(4/3:ℝ)*referenceRadius p+referenceRadius p:=add_le_add bound rr
           _ = ((G/a)^(4/3:ℝ)+1)*referenceRadius p:=by ring
           _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans rr)
    · have low:(n:ℝ)≤(N:ℝ):=by exact_mod_cast (lt_of_not_ge large).le
      have kk : (N:ℝ)+1≤k:=le_max_left _ _
      have H : (n:ℝ)+1≤k*referenceRadius p := calc
        (n:ℝ)+1≤(N:ℝ)+1 := by linarith only [low]
        _≤k := kk
        _≤_ := le_mul_of_one_le_right kp.le rr
      exact H
  · have H:=aspect (minority p) n failed.1 failed.2
    rw [mul_comm (81:ℝ)]
    exact (le_div_iff₀ (by norm_num:(0:ℝ)<81)).mp H

theorem exterior_from_upper_product_and_four (four:CriticalSingleHexLower) (rsw:HighMajorityRSW2)
    (product:∀ε:ℝ,0<ε→ε<1/2→UpperAtFirstFailure ε):OffCriticalCrossingDecay:=
  outside_decay_from_one_measured_scale (near_easy_from_square_failure four rsw product)

#print axioms ordered_lower_of_single_hex_order
#print axioms near_easy_from_square_failure
#print axioms exterior_from_upper_product_and_four
end KiwiLean.R404.Triangular.Nolin
end
