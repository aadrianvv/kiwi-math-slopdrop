import PositiveRadialSeries
import ExactLogEnvelope
namespace KiwiLean.P3a
open PowerSeries Filter
open scoped BigOperators

theorem exists_nonneg_real_nth_root {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) {k : ℕ} (hk : 0<k) :
    ∃ s : ℝ, 0 ≤ s ∧ s<1 ∧ s^k=r ∧ r≤s := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (r:ℂ) hk
  let s := ‖y‖
  have he : s^k=r := by
    have H := congrArg norm hy
    rwa [norm_pow,Complex.norm_real,Real.norm_of_nonneg hr] at H
  have hs : s<1 := (pow_lt_one_iff_of_nonneg (norm_nonneg y) hk.ne').mp (he ▸ hr1)
  have he' := pow_le_pow_of_le_one (norm_nonneg y) hs.le (show 1≤k from hk)
  exact ⟨s,norm_nonneg _,hs,he,by rwa [pow_one,he] at he'⟩

/-- The positive-radius order is exactly 1/d. In power form the radial
indicator to the d-th power times the radial gap stays between explicit
positive constants near one. -/
theorem positive_radial_power_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ r₀ : ℝ, 0≤r₀ ∧ r₀<1 ∧ ∀ r : ℝ, r₀≤r → r<1 →
      (C:ℝ)/2 ≤ (1-r)*(radialIndicator A r)^Fintype.card ι ∧
        (1-r)*(radialIndicator A r)^Fintype.card ι ≤ 2*(C:ℝ)*(∑ i,w i : ℕ) := by
  classical
  obtain ⟨Q,hQ,hF⟩ := exact_weighted_analytic_product hw A N C hcount
  let E (r : ℝ) : ℝ := Q.eval₂ (Int.castRingHom ℝ) r
  have hE : E 1 = C := by dsimp [E]; rw [Polynomial.eval₂_at_one,hQ,map_natCast]
  have hCont : ContinuousAt E 1 := by
    have HH : Continuous (fun r : ℝ => (Q.map (Int.castRingHom ℝ)).eval r) :=
      (Q.map (Int.castRingHom ℝ)).continuous
    exact (by simpa only [Polynomial.eval_map] using HH.continuousAt)
  have hC : (0:ℝ)<C := by exact_mod_cast hc
  have heU : ∀ᶠ x in nhds (1:ℝ), E x < 2*(C:ℝ) :=
    hCont.eventually_lt (continuousAt_const (y:=2*(C:ℝ))) (by rw [hE]; linarith)
  have heL : ∀ᶠ x in nhds (1:ℝ), (C:ℝ)/2 < E x :=
    (continuousAt_const (y:=(C:ℝ)/2)).eventually_lt hCont (by rw [hE]; linarith)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (heL.and heU)
  let r₀ := max 0 (1-ε/2)
  have hr₀0 : 0≤r₀ := le_max_left _ _
  have hr₀1 : r₀<1 := max_lt zero_lt_one (by linarith)
  have hQbound (r : ℝ) (hr : r₀≤r) (h1 : r<1) : (C:ℝ)/2 < E r ∧ E r < 2*(C:ℝ) := by
    apply hball
    have hh := (le_max_right 0 (1-ε/2)).trans hr
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1.le)]
    linarith
  let S := Finset.univ.image w
  have hS : S.Nonempty := Finset.univ_nonempty.image w
  let k := S.min' hS
  let m := S.max' hS
  obtain ⟨i₀,_,hki⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  obtain ⟨i₁,_,hmi⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  have hk : 0<k := by change 0 < S.min' hS; rw [← hki]; exact hw i₀
  have hm : 0<m := by change 0 < S.max' hS; rw [← hmi]; exact hw i₁
  have hmin (i : ι) : k≤w i := Finset.min'_le S _ (Finset.mem_image_of_mem w (Finset.mem_univ _))
  have hmax (i : ι) : w i≤m := Finset.le_max' S _ (Finset.mem_image_of_mem w (Finset.mem_univ _))
  have hms : (m:ℝ)≤(∑ i,w i : ℕ) := by
    change (↑(S.max' hS) : ℝ) ≤ (∑ i,w i : ℕ)
    rw [← hmi]
    exact_mod_cast (Finset.single_le_sum (f:=w) (fun j _ => Nat.zero_le _) (Finset.mem_univ i₁))
  refine ⟨r₀,hr₀0,hr₀1,?_⟩
  intro r hr hr1
  have h0 := hr₀0.trans hr
  have hgap : 0≤1-r := sub_nonneg.mpr hr1.le
  let d := Fintype.card ι
  have hPos (t : ℝ) (h0 : 0≤t) (h1 : t<1) : 0≤radialIndicator A t :=
    zero_le_one.trans (radialIndicator_one_le A hA h0 h1)
  constructor
  · obtain ⟨s,hs0,hs1,hsk,hrs⟩ := exists_nonneg_real_nth_root h0 hr1 hk
    have hp (i : ι) : s^w i ≤ r := hsk ▸ pow_le_pow_of_le_one hs0 hs1.le (hmin i)
    have hprod :
        (∏ i,radialIndicator A (s^w i)) ≤ (radialIndicator A r)^d := by
      have H := Finset.prod_le_prod₀ (s:=Finset.univ)
        (f:=fun i => radialIndicator A (s^w i)) (g:=fun _ => radialIndicator A r)
        (fun i _ => hPos _ (pow_nonneg hs0 _) (pow_lt_one₀ hs0 hs1 (hw i).ne'))
        (fun i _ => radialIndicator_mono A (pow_nonneg hs0 _) hr1 (hp i))
      simpa only [Finset.prod_const, Finset.card_univ] using H
    have HH := (hQbound s (hr.trans hrs) hs1).1.le
    have HP := positive_radial_product A w Q hF hs0 hs1
    change (1-s) * _ = E s at HP
    rw [←HP] at HH
    exact HH.trans (mul_le_mul (by linarith) hprod
      (Finset.prod_nonneg (fun i _ => hPos _ (pow_nonneg hs0 _) (pow_lt_one₀ hs0 hs1 (hw i).ne'))) hgap)
  · obtain ⟨s,hs0,hs1,hsm,hrs⟩ := exists_nonneg_real_nth_root h0 hr1 hm
    have hp (i : ι) : r ≤ s^w i := hsm ▸ pow_le_pow_of_le_one hs0 hs1.le (hmax i)
    have hprod :
        (radialIndicator A r)^d ≤ ∏ i,radialIndicator A (s^w i) := by
      have H := Finset.prod_le_prod₀ (s:=Finset.univ)
        (f:=fun _ : ι => radialIndicator A r) (g:=fun i => radialIndicator A (s^w i))
        (fun _ _ => hPos _ h0 hr1)
        (fun i _ => radialIndicator_mono A h0 (pow_lt_one₀ hs0 hs1 (hw i).ne') (hp i))
      simpa only [Finset.prod_const, Finset.card_univ] using H
    have hgap' : 1-r ≤ (m:ℝ)*(1-s) := by rw [←hsm]; exact one_sub_pow_le_mul_gap hs0 hs1.le m
    have HP := positive_radial_product A w Q hF hs0 hs1
    change (1-s) * _ = E s at HP
    apply (mul_le_mul hgap' hprod (pow_nonneg (hPos _ h0 hr1) _)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hs1.le))).trans
    rw [mul_assoc, HP]
    have H := mul_le_mul_of_nonneg_left (hQbound s (hr.trans hrs) hs1).2.le
      (show 0≤(m:ℝ) by positivity)
    have HH := mul_le_mul_of_nonneg_left hms (show 0≤2*(C:ℝ) by positivity)
    nlinarith

#print axioms positive_radial_power_bounds
end KiwiLean.P3a
