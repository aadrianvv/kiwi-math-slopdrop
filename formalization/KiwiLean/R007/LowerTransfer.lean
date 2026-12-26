import KiwiLean.R007.LowerField

/-! # The unconditioned geometric pair survives the central cuts at the stationary rate -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

def centralCuts (d K H : ℕ) : Set (ArrayPair d) :=
  {v | ∀ k : ℕ, K ≤ k → k ≤ H → cappedMass k v.1 ≤ cappedMass k v.2}

def bufferedCuts (M η : ℝ) (d K H : ℕ) : Set (ArrayPair d) :=
  {v | ∀ k : ℕ, K ≤ k → k ≤ H → η*√(k:ℝ) ≤ lowGap M v k}

theorem buffered_subset {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η) (d K H : ℕ) :
    bufferedCuts M η d K H ⊆ centralCuts d K H := by
  intro v hv k hk hk'
  have hl := (mul_nonneg hη (sqrt_nonneg (k:ℝ))).trans (hv k hk hk')
  rw [lowGap,le_div_iff₀ hM,zero_mul,sub_nonneg] at hl
  exact Nat.cast_le.mp hl

theorem Block.reverse_buffered {M ε r : ℝ} {hM : 0 < M} {d : ℕ} (A : Block hM 0 d ε r)
    (hε : 0 ≤ ε) {K H : ℕ} (hK : 0 < K) {δ η : ℝ} (hd : η + 2*ε*(K:ℝ)^(-(1/192:ℝ)) ≤ δ) :
    whitePrice hM d K H (-δ) ≤
      (pairLaw (boltzTilt M hM) d).real (bufferedCuts M η d K H) + 2*r := by
  let G := whiteSurvival d K H (-δ)
  let E := bufferedCuts M η d K H
  have hx : MeasurePreserving A.x A.μ (wingLaw (boltzTilt M hM) d) := by
    simpa only [wingLaw,tailWingLaw,Nat.zero_add] using A.geom
  have hg := A.gauss.prod A.gauss
  let B := (A.bad ×ˢ Set.univ) ∪ (Set.univ ×ˢ A.bad)
  have he : Prod.map A.g A.g ⁻¹' G ⊆ (Prod.map A.x A.x ⁻¹' E) ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    left
    intro k hk hk'
    have h1 := A.bound z.1 (fun h' => h (.inl ⟨h',Set.mem_univ _⟩)) k (hK.trans_le hk)
    have h2 := A.bound z.2 (fun h' => h (.inr ⟨Set.mem_univ _,h'⟩)) k (hK.trans_le hk)
    have h3 := pair_discrepancy hM (A.x z.1) (A.x z.2) (A.g z.1) (A.g z.2) k
    have h4 : - -δ * √(k:ℝ) ≤ whiteGap (A.g z.1) (A.g z.2) k := hz k hk hk'
    have hl : η * √(k:ℝ) ≤ lowGap M (A.x z.1,A.x z.2) k := by
      linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1,h3,h4,
        mul_le_mul_of_nonneg_left (alpha_rel hK hk) hε,
        mul_le_mul_of_nonneg_right hd (sqrt_nonneg (k:ℝ))]
    exact hl
  change ((whiteCells hM 0 d).prod (whiteCells hM 0 d)).real G ≤
    ((wingLaw _ d).prod (wingLaw _ d)).real E + 2*r
  rw [measureReal_def,measureReal_def,← (hx.prod hx).measure_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet,← hg.measure_preimage
    (measurable_whiteSurvival d K H _).nullMeasurableSet]
  apply (measureReal_mono he).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  unfold B
  apply (measureReal_union_le _ _).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,one_mul,two_mul]
  exact add_le_add A.price A.price

theorem Block.reverse {M ε r : ℝ} {hM : 0 < M} {d : ℕ} (A : Block hM 0 d ε r)
    (hε : 0 ≤ ε) {K H : ℕ} (hK : 0 < K) {δ : ℝ} (hd : 2*ε*(K:ℝ)^(-(1/192:ℝ)) ≤ δ) :
    whitePrice hM d K H (-δ) ≤
      (pairLaw (boltzTilt M hM) d).real (centralCuts d K H) + 2*r := by
  exact (A.reverse_buffered hε hK (show 0 + 2*ε*(K:ℝ)^(-(1/192:ℝ)) ≤ δ by simpa only [zero_add] using hd) (H:=H)).trans
    (add_le_add (measureReal_mono (buffered_subset hM le_rfl _ _ _)) le_rfl)

namespace Rate
theorem slope_margin (N m : ℕ) :
    inset (time m) ≤ cost * slope N (time m) * √(stop N m:ℝ) := by
  rw [slope,inset,stop_eq,sqrt_eq_rpow,←exp_mul,mul_assoc,←exp_add,
    show -(N/2+3/4:ℝ)*time m + (N+1)*time m*(1/2) = -time m/4 by ring]
  exact le_mul_of_one_le_left (exp_pos _).le (by unfold cost; linarith [Pressure.momentCost_nonneg])

theorem central_buffered {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, ∀ hM : 0 < M, (2:ℝ)^span N m ≤ M →
      exp (-(E*N*time m))/2 ≤
        (pairLaw (boltzTilt M hM) (2^span N m)).real
          (bufferedCuts M (inset (time m)) (2^span N m) (2^m) (stop N m)) := by
  obtain ⟨Ω,m₀,P,_,J,law⟩ := KiwiLean.P4a.Isonormal.exists_family Driving
  obtain ⟨l,hl⟩ := exists_nat_gt (E*N*384)
  let p := 2*(l+48)
  have hp : E*N < (p:ℝ)/384 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 384)).mpr
      (hl.trans_le (by exact_mod_cast (show l ≤ p by unfold p; omega)))
  have ht := (cell_loss (E*N) N).add (coupling_loss hp N)
  unfold Negligible at ht
  have hs := (time_large.const_mul_atTop (show (0:ℝ) < N by exact_mod_cast hN)).eventually
    (positive_price law hθ hD pref he)
  obtain ⟨b,_,hb,hb',hbe,_⟩ := KiwiLean.P4b.Dyadic.rate zero_lt_one 0
  filter_upwards [hs,barrier_small N hb hbe,ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hsmall hbad
  intro M hM hd
  let δ := barrier (span N m) (2^m) (stop N m) (slope N (time m)) (width (time m))
  have hδ : 0 ≤ δ := by have := cost_pos; unfold δ barrier slope width; positivity
  have h1 : δ + inset (time m) ≤ envelope (time m+N*time m) := by
    have hpos : 0 < 1-b := by linarith
    exact le_trans (le_add_of_nonneg_right (by unfold width; positivity)) hsmall
  have hh := time_nonneg m
  have hx := hm _ _ hh h1
  have hy : log (stop N m) ≤ log ((2^m:ℕ):ℝ) + N*time m := by
    rw [(log_times N m).1,(log_times N m).2]
  have hz := positive_samples law (by positivity) (by positivity) hy (δ + inset (time m))
  rw [(log_times N m).1] at hz
  have h2 := whitePrice_lower (K:=2^m) law hM (show 0 ≤ inset (time m) from (exp_pos _).le) hδ
    (by positivity) (cuts N m).2 (by exact_mod_cast hd)
  obtain ⟨A⟩ := initial_windows hM (span N m) hd (show 96 ≤ p by unfold p; omega)
    (even_two_mul _) (show 0 < width (time m) from exp_pos _)
  have h3 : whitePrice hM (2^span N m) (2^m) (stop N m) (-δ) ≤
      (pairLaw (boltzTilt M hM) (2^span N m)).real
        (bufferedCuts M (inset (time m)) (2^span N m) (2^m) (stop N m)) + couplingCost (span N m) p (width (time m)) :=
    A.reverse_buffered (by unfold width; positivity) (by positivity)
      (add_le_add (slope_margin N m) le_rfl)
  rw [←mul_assoc] at hx
  rw [←le_div_iff₀' (exp_pos _),div_eq_mul_inv (1/2:ℝ) (exp _),←exp_neg] at hbad
  linarith only [hx,hz,h2,h3,hbad]

theorem central_lower {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, ∀ hM : 0 < M, (2:ℝ)^span N m ≤ M →
      exp (-(E*N*time m))/2 ≤
        (pairLaw (boltzTilt M hM) (2^span N m)).real
          (centralCuts (2^span N m) (2^m) (stop N m)) := by
  filter_upwards [central_buffered hθ hD pref he hN] with m hm
  intro M hM h
  exact (hm M hM h).trans (measureReal_mono (buffered_subset hM (exp_pos _).le _ _ _))

#print axioms central_buffered
#print axioms central_lower
end Rate
end KiwiLean.R007.Switch.Low
