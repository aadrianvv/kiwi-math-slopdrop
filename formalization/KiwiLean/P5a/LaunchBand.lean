import KiwiLean.P5a.LaunchBound
import KiwiLean.P5a.TinyKilled

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- Even time slots after the first event of a crossing. -/
def delay (T i : ℕ) := (T+i)+(T+i)

/-- Estimates conditional on an exact skeleton word. The reference
mass is the part of that word with a safe launch. No conditional
independence claim is used. -/
def Offers (π : Measure Proposal) [IsProbabilityMeasure π] (ε δ c C R : ℝ) : Prop :=
  0 < band ε R ∧
  ∀ (N k : ℕ) (w : ℕ → Bool), w k = true →
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ √(band ε R) →
    ∀ J : Set ℝ, MeasurableSet J → Ioo a b ⊆ J → J ⊆ Icc a b →
    let T := band ε R
    let H := window R (δ*R) N k w J
    let p := (source π).real (selected R (δ*R) N k w)
    (∀ i < T,
      c * ((b-a)/√T) * p ≤ (source π).real (H (delay T i)) ∧
      (source π).real (H (delay T i)) ≤ C * ((b-a)/√T) * p) ∧
    ∀ i j : ℕ, i < j →
      (source π).real (H (delay T i) ∩ H (delay T j)) ≤
        C * ((b-a)/√(j-i:ℕ)) * (source π).real (H (delay T i))

theorem release_radius {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/5 ∧ ∀ᶠ R in atTop, δ * R ≤ √(band ε R) := by
  let δ := min (1/5) (ε/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop 0,(band_tendsto he).eventually
    (eventually_ge_atTop 1)] with R hR hN
  have hw : ε^2 * R^2 < band ε R + (1:ℝ) := Nat.lt_floor_add_one _
  have hn : (1:ℝ) ≤ band ε R := by exact_mod_cast hN
  apply (Real.le_sqrt' (mul_pos hd hR)).mpr
  rw [mul_pow]
  have hδ : δ^2 ≤ (ε/2)^2 := pow_le_pow_left₀ hd.le (min_le_right _ _) _
  have h := mul_le_mul_of_nonneg_right hδ (sq_nonneg R)
  linarith

theorem offers_of_killed {ε c C : ℝ}
    (hp : ∀ᵐ p ∂π, live p) (he : 0 < ε) (hc : 0 < c) (hC : 0 < C)
    (hk : KilledWindows π 2 ε c C) :
    ∃ δ c' C' : ℝ, 0 < δ ∧ δ ≤ 1/5 ∧ 0 < c' ∧ 0 < C' ∧
      ∀ᶠ R in atTop, Offers π ε δ c' C' R := by
  obtain ⟨M,_,hm⟩ := near_mass π
  obtain ⟨δ,hd,hd',hdR⟩ := release_radius he
  refine ⟨δ,c*(π.real (near M)/2),2*C,hd,hd',by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hdR,hk.2,
    (tendsto_id.const_mul_atTop hd).eventually (eventually_ge_atTop M)] with R hR hdT hT hM
  change M ≤ δ * R at hM
  have hd₀ := mul_le_mul_of_nonneg_right hd' hR.le
  have hδ : δ*R < R := by linarith
  let T := band ε R
  have htp : 0 < T := hT.1
  refine ⟨htp,?_⟩
  intro N k w hu a b ha hab hb J hJ hi ho
  have hf := test_bin hJ
  have hpos : ∀ x ∈ J, 0 ≤ x := fun _ hx => ha.trans (ho hx).1
  have hout (x : ℝ) (hx : x ∉ Icc a b) : J.indicator (1 : ℝ → ℝ) x = 0 :=
    Set.indicator_of_notMem (mt (fun h => ho h) hx) _
  have hin (x : ℝ) (hx : x ∈ Ioo a b) : J.indicator (1 : ℝ → ℝ) x = 1 :=
    Set.indicator_of_mem (hi hx) _
  have hup (l u : ℕ) (hl : 0 < l) (hlu : l ≤ u) (z : ℝ) :
      land π R u (J.indicator 1) z ≤ C * ((b-a)/√l) := by
    refine (hk.1 R u (hl.trans_le hlu) a b hab _ hf hout z).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (sub_nonneg.mpr hab.le) le_rfl
      (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hlu))) hC.le
  have hw : 0 < b-a := sub_pos.mpr hab
  constructor
  · intro i hit
    have hu' : T ≤ delay T i := by unfold delay; omega
    have hl (z : ℝ) (hz : |z| ≤ δ*R) :
        c * ((b-a)/√T) ≤ land π R (delay T i) (J.indicator 1) z := by
      have hh := abs_le.mp hz
      apply hT.2 (T+i) (Nat.le_add_right _ _) (Nat.add_le_add_left hit.le _)
        a b hab _ hf hout hin z
      · linarith
      · linarith [Real.sqrt_nonneg (band ε R)]
      · linarith
    have H := window_mass hp hR hu hJ hpos hM hδ N (delay T i)
      (show 0 ≤ c * ((b-a)/√T) by positivity)
      (show 0 ≤ C * ((b-a)/√T) by positivity)
      (fun z hz => ⟨hl z hz,hup T _ htp hu' z⟩)
    rw [mul_right_comm c _ (π.real (near M)/2),← mul_assoc 2 C] at H
    exact H
  · intro i j hij
    let n := delay T j - delay T i
    have hn : j-i ≤ n := by unfold n delay; omega
    have heq : delay T i+n = delay T j := by unfold n delay; omega
    have H := window_pair hp hR hu hJ hpos N (δ*R) (delay T i) n
      (show 0 ≤ C * ((b-a)/√(j-i:ℕ)) by positivity)
      (hup _ n (Nat.sub_pos_of_lt hij) hn)
    rw [heq,← mul_assoc 2 C] at H
    exact H

theorem bounded_launch {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
    (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hm : Moments μ) (hv : 0 < ∫ x, x^2 ∂μ) :
    ∃ (π : Measure Proposal) (hπ : IsProbabilityMeasure π) (ε δ c C : ℝ),
      (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1/5 ∧
      0 < c ∧ 0 < C ∧ ∀ᶠ R in atTop, @Offers π hπ ε δ c C R := by
  obtain ⟨π,ε,c,C,hπ,hp,he,hε,hc,hC,hk,_⟩ := killed_windows hμ hD hm hv
    (show (0:ℝ) < 2 by norm_num)
  let : IsProbabilityMeasure π := hπ
  obtain ⟨δ,c',C',hδ,hδ',hc',hC',h⟩ := offers_of_killed hp hε hc hC hk
  exact ⟨π,hπ,ε,δ,c',C',hp,he,hε,hδ,hδ',hc',hC',h⟩

end
end KiwiLean.P5a.Crossing.Dual.Launch