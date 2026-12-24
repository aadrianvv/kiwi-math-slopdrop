import KiwiLean.R007.RateLosses

/-! # A common vanishing bound uniform in every admissible dyadic choice -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier BlockApprox
open scoped ENNReal NNReal Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem priced (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {B E D : ℝ} {N : ℕ} (hN : 0 < N) (hD : D < E*N)
    (price : ∀ᶠ T : ℝ in atTop, ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
          P.real (softInterval J a T δ) ≤ B*exp (-(E*T))) :
    ∃ U : ℕ → ℝ, Negligible D U ∧ ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, ∀ hM : 0 < M,
      (2:ℝ)^span N m ≤ M →
      whitePrice hM (2^span N m) (2^m) (stop N m)
        (barrier (span N m) (2^m) (stop N m) (slope N (time m)) (width (time m))) ≤ U m := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((D + ((N:ℝ)+1))*384)
  obtain ⟨b,q,hb,hb',he,hq,hs⟩ := KiwiLean.P4b.Dyadic.rate zero_lt_one l
  have hq' : D + ((N:ℝ)+1) < (q:ℝ)/384 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 384)).mpr (hl.trans (by exact_mod_cast hq))
  refine ⟨_,((plain hD B).add (mesh_loss hq' b)).add (cell_loss D N),?_⟩
  have hp := (time_large.const_mul_atTop (show (0:ℝ) < N by exact_mod_cast hN)).eventually price
  filter_upwards [hp,barrier_small N hb he] with m hm hsmall
  intro M hM hd
  have ht := time_nonneg m
  have h := cuts N m
  let δ := barrier (span N m) (2^m) (stop N m) (slope N (time m)) (width (time m))
  have hδ : 0 ≤ δ := by
    have := cost_pos
    unfold δ barrier slope width
    positivity
  apply (whitePrice_bound law hM (exp_pos (-time m/4)).le hδ (by positivity)
    h.2 (by exact_mod_cast hd)).trans
  apply add_le_add _ le_rfl
  have hl' : log ((2^m:ℕ):ℝ) + N*time m ≤ log (stop N m) := by
    rw [(log_times N m).1,(log_times N m).2]
  apply (sample_interval law (le_refl (2^m)) h.1 hb hb' he hs
    (exp_pos (time m /384)) (by positivity) hl' _).trans
  apply add_le_add _ le_rfl
  rw [(log_times N m).1,mul_assoc E]
  exact hm _ _ ht hsmall

theorem dyadic_bound (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {B E D : ℝ} {N : ℕ} (hN : 0 < N) (hD : D < E*N)
    (price : ∀ᶠ T : ℝ in atTop, ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
          P.real (softInterval J a T δ) ≤ B*exp (-(E*T))) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℕ → ℝ, Negligible D U ∧
      ∃ n₀ : ℕ, ∀ᶠ m : ℕ in atTop, ∀ n ≥ n₀,
      (2:ℝ)^span N m ≤ sideCut * temperature n / 2 →
        (conjugateProbability n).toReal ≤ C*(U m + shortCost n) := by
  obtain ⟨C,hC,h⟩ := discrete_gaussian_upper
  obtain ⟨U,hu,hprice⟩ := priced law hN hD price
  obtain ⟨l,hl⟩ := exists_nat_gt (D*384)
  let p := 2*(l+48)
  have hp : D < (p:ℝ)/384 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 384)).mpr (hl.trans_le (by exact_mod_cast
      (show l ≤ p by unfold p; omega)))
  refine ⟨C,hC,_,(hu.add (coupling_loss hp N)).add (slope_loss D N),?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  refine ⟨n₀,?_⟩
  filter_upwards [hprice,slope_small N] with m hm hs
  intro n hn₀ hd
  have hn := h₀ n hn₀
  have hM := temperature_pos n
  have hfit : (2:ℝ)^span N m ≤ temperature n :=
    hd.trans (by linarith [mul_le_mul_of_nonneg_right cut_le_one hM.le])
  apply (hn _ (2^m) _ hd (by positivity) (cuts N m).2 _ _ (by unfold slope; positivity)
    hs (exp_pos (time m/384)) p (by unfold p; omega) (even_two_mul _)).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply (add_le_add (add_le_add (add_le_add (hm _ hM hfit) le_rfl) le_rfl) le_rfl).trans_eq
  exact add_right_comm _ _ _

#print axioms priced
#print axioms dyadic_bound
end KiwiLean.R007.Switch.Low.Rate
