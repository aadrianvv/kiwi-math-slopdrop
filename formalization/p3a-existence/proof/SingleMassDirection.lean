import OrthantSeparatesDirections
import CommonBaseDirectionalFactor
import RadialRayIntegralProfile

namespace KiwiLean.P3a
open ArithmeticFunction MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1600000

theorem single_nonunit_denominator_values {ι : Type*} (I : Finset ι) (D : ι→ℤ)
    (hD : ∀ i∈I, 0<D i) {n : ℕ} (hn : 1<n) (hm : ∏ i∈I,D i = (n:ℤ))
    (h2 : ¬∃ i∈I,∃ j∈I,i≠j ∧ 1<D i ∧ 1<D j) :
    ∃ i∈I, D i=(n:ℤ) ∧ ∀ j∈I,j≠i → D j=1 := by
  classical
  have H : ∃ i∈I,1<D i := by
    by_contra! h
    have H := Finset.prod_congr rfl (fun i hi => show D i = (1:ℤ) by have h' := hD i hi;have h'' := h i hi;omega)
    rw [hm,Finset.prod_const_one] at H
    omega
  obtain ⟨i,hi,h1⟩ := H
  have he (j : ι) (hj : j∈I) (hne : j≠i) : D j=1 := by
    have H : ¬1<D j := fun H => h2 ⟨i,hi,j,hj,hne.symm,h1,H⟩
    have hp := hD j hj
    omega
  refine ⟨i,hi,?_,he⟩
  have hI : (∏ j∈I.erase i,D j)=1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact he j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rwa [←Finset.mul_prod_erase _ _ hi,hI,mul_one] at hm

/-- Full necessity for the positive-weight existence theorem, derived
from the actual eventually constant ordered representation counts. -/
theorem normalized_counts_force_cyclic_tiling {ι : Type*} [Fintype ι]
    (hd : 1 < Fintype.card ι) (w : ι→ℕ) (hw : ∀ i, 0<w i)
    (A : Set ℕ) (hA : 0∈A) (N C : ℕ) (hc : 0<C)
    (hcount : ∀ n≥N,repCount w A n=C) :
    IsPositiveWeightTiling w := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hd)
  obtain ⟨B,hB,U₀,S,Q,E₀,U,m,G,P,D,J,_,_,hS,hws,_,hE,hm,hU,hPG,hDen,hprod,hDiv,hQ,hQone,hRad⟩ :=
    normalized_counts_Euler_directional_normal_form w hw A hA N C hc hcount
  let E := eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))
  let T (x : S→ℕ) := (polynomialOrthantTail x E₀ : ℚ) + ∑ v∈U,directionalOrthantTail m v (P v) x
  have hpos := Nat.zero_lt_one.trans hd
  obtain ⟨p,hp,hStable⟩ := grouped_orthant_mass_stable E E₀ U m hm G P
    (fun u hu => (hU u hu).1) hPG hE
  have hT := orthant_mass_solves_clipped_equation S w E Q hQ p hp T hStable
  have hT0 := grouped_orthant_mass_zero hpos S w T Q hQone hT
  have hLo (x : S→ℕ) : -(1/(Fintype.card ι:ℚ)) ≤ T x := by
    have h := grouped_orthant_mass_lower_bound S w E Q E₀ U m hm G P
      (fun u hu => (hU u hu).1) hPG hE hQ hRad x
    have hh : -(1/(Fintype.card ι:ℝ)) ≤ (T x:ℝ) := by simpa only [one_div] using h
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact hh
  have hsep := directional_mass_has_at_most_one_nonunit U m (Fintype.card ι) hm hd
    E₀ P D J G hU hPG hDen hprod hT0 hLo
  obtain ⟨u,hu,huMass,hOne⟩ := single_nonunit_denominator_values U
    (fun v => MvPolynomial.eval (fun _ => (1:ℤ)) (D v)) (fun v hv => (hDen v hv).2.2)
    hd hprod hsep
  obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU u hu).1
  have hur : 0<u r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
  have hUdiv : D u ∣ weightMvPolynomial S w := (Finset.dvd_prod_of_mem D hu).trans hDiv
  have hBin : D u ∣ rayBinomial (m • u) := by
    rw [rayBinomial_factor_geometric]
    exact (hDen u hu).2.1.trans (dvd_mul_right _ _)
  have hDs := primitive_direction_binomial_divisor_support u (hU u hu).1 (hU u hu).2 m hm (D u) hBin
  have hrep (n : ℕ) (hn : N≤n) : ∃ x : ι→ℕ, (∑ i,w i*x i)=n := by
    have hne : Nonempty (Rep w A n) := by
      by_contra! h
      have hh := hcount n hn
      simp [repCount] at hh
      omega
    obtain ⟨x⟩ := hne
    exact ⟨x.val,x.property.2⟩
  obtain ⟨k,hk0,hk,hb,hwk⟩ := common_base_vectors_of_mass_factor S w
    hS hw hws N hrep u r hur (hU u hu).1 (hU u hu).2 (D u) hDs hUdiv huMass
  obtain ⟨g,hg0,hg⟩ := radial_nat_of_integer_drop T u (Fintype.card ι) hT0 hLo
    (directional_line_mass_integer_shift U u hu m hm E₀ P D J G hU hPG hDen hOne)
  have hg1 := radial_eventual_unit_from_lattice S u r hur w k hk T Q hT g hg
  exact positive_weight_tiling_of_radial_eventual_unit w k hb hwk hk0 g hg0 hg1

theorem positive_weights_eventually_constant_iff {ι : Type*} [Fintype ι]
    (hd : 1 < Fintype.card ι) (w : ι→ℕ) (hw : ∀ i, 0<w i) :
    (∃ c>0, Achieves w c) ↔ IsPositiveWeightTiling w :=
  positive_weights_iff_of_normalized_necessity (normalized_counts_force_cyclic_tiling hd w hw)

#print axioms normalized_counts_force_cyclic_tiling
#print axioms positive_weights_eventually_constant_iff
end KiwiLean.P3a
