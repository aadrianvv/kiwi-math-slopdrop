import KiwiLean.R007.OrdinaryTiltedMark
import KiwiLean.R007.OrdinaryMarkedPrice

/-! Simultaneous fixed-mark approximation of both ends and the centered
area sum. The latter factors as an independent Gaussian tail, while the
area difference is tested jointly with the slope on the right cap. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockFourier.MacroBridge
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem marked_three_approximations {X : Type} [MeasurableSpace X] (Q : Measure X)
    (E G H E' G' H' : Set X) (ε Z : ℝ)
    (he : |Q.real ((G ∩ H) ∩ E) - Q.real ((G ∩ H) ∩ E')| ≤ ε/3 * Z)
    (hg : |Q.real ((E' ∩ H) ∩ G) - Q.real ((E' ∩ H) ∩ G')| ≤ ε/3 * Z)
    (hh : |Q.real ((E' ∩ G') ∩ H) - Q.real ((E' ∩ G') ∩ H')| ≤ ε/3 * Z) :
    |Q.real ((G ∩ H) ∩ E) - Q.real ((E' ∩ G') ∩ H')| ≤ ε * Z := by
  rw [show (E' ∩ H) ∩ G = (G ∩ H) ∩ E' by ext; simp only [mem_inter_iff]; tauto,
    show (E' ∩ H) ∩ G' = (E' ∩ G') ∩ H by ext; simp only [mem_inter_iff]; tauto] at hg
  exact (abs_sub_le _ (Q.real ((G ∩ H) ∩ E')) _).trans
    ((add_le_add he ((abs_sub_le _ _ _).trans (add_le_add hg hh))).trans_eq (by ring))

theorem marked_caps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {a ε θ : ℝ} (ap : 0 < a) (au : a < 1)
    (ep : 0 < ε) (tp : 0 < θ) (r s d : ℝ) :
    ∃ (j p : ℕ) (L : ℝ) (v : Fin (p+1) → Driving)
      (A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)))
      (B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))),
      (∀ i, sheetSupported (Ioc 0 L) (entranceLoad j i)) ∧
      (∀ i, sheetSupported (Ioc 0 L) (v i)) ∧ MeasurableSet A ∧ MeasurableSet B ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → ∀ mp : ∀ n, 0 < M n, (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let S := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict S).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm (mp n) lim z).swap
      |Q.real (F ⁻¹' (ordinaryCompactComparison K a (m n) (slopeThreshold (M n) r) ∩
        areaMarks (mp n) (m n) s d)) -
        ((ordinaryCapLaw P j).prod (P.restrict S)).real (ordinaryCapEvent J L T v A B) *
        sumTailPrice θ s| ≤ ε * P.real S := by
  have third : 0 < ε/3 := by positivity
  obtain ⟨j,_,_,left⟩ := slope_integer_entrance_cap law kp third (|r| * K)
  obtain ⟨p,R,_,_,right⟩ := tilted_integer_exit law ap au third tp r d
  let L := max (R : ℝ) (log ((2:ℝ)^j))
  let v := ordinaryExitProbe false a θ p R L
  let B := ordinaryRightMark j (tiltedExitMark J a θ r d p R L)
  refine ⟨j,p,L,v,ordinaryLeftMark J j kp,B,entrance_load_supported (le_max_right _ _),
    ordinary_exit_probe_supported false a θ p R (le_max_left _ _),
    ordinary_left_mark_meas J j kp,
    ordinary_right_mark_meas j (tilted_exit_mark_meas J a θ r d p R L),?_⟩
  intro m M ml mp cap heat
  have large := tendsto_atTop_mono' atTop cap (tendsto_natCast_atTop_atTop.comp ml)
  have tail := sum_tail_limit mp large cap heat tp
  filter_upwards [ml.eventually left,right ml cap heat,
    sum_threshold_replacement law ml mp cap heat tp third,
    tail.eventually (lt_mem_nhds (sqrt_pos.mpr (clock_positive tp)))] with n l g hsum pos
  intro hm lim ι _ t h T time times levels S Q F
  let b := slopeThreshold (M n) r
  let E := F ⁻¹' ordinaryEarlyComparison K (m n) b
  let G := F ⁻¹' tiltedExit a (M n) r d (m n)
  let H := {z | s ≤ wingTotal (M n) (mp n) (F z)}
  let E' := entranceData J l.1 ⁻¹' ordinaryEntranceMark j kp
  let D := {z | 0 ≤ tiltedMinimum J a θ r d p R (m n) z}
  let G' := {z : PermanentSample Ω (m n) | z.1.1 ∈ D}
  let H' := {z : PermanentSample Ω (m n) | s ≤ sumAmplitude θ * J (sumUnit (m n) (M n)) z.1.2}
  have bound : ∀ k ≤ K, |b k| ≤ K + |r| * K*sqrt (M n) := by
    intro k hk
    rw [show b k = r * sqrt (M n) * k from rfl,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
      Nat.abs_cast,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
      (abs_nonneg r)) (sqrt_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  have he := l.2 l.1 hm (mp n) lim t h time le_rfl times levels b bound (G ∩ H)
  have hg := g hm (mp n) lim t h time times levels (E' ∩ H)
  have hh := hsum hm lim t h time times levels (E' ∩ G') s
  have price := marked_three_approximations Q E G H E' G' H' ε (P.real S) he hg hh
  have md : MeasurableSet D :=
    measurableSet_le measurable_const (tilted_minimum_meas J a θ r d p R (m n))
  have eq : Q.real ((E' ∩ G') ∩ H') =
      ((ordinaryCapLaw P j).prod (P.restrict S)).real
        (ordinaryCapEvent J L T v (ordinaryLeftMark J j kp) B) * sumTailPrice θ s :=
    (sum_price_exact law l.1 kp pos (P.restrict S) md θ s).trans
      (congrArg (· * sumTailPrice θ s) (tilted_cap_identity law (P.restrict S) l.1 kp a θ r d p R L))
  rw [eq] at price
  have reorder : F ⁻¹' (ordinaryCompactComparison K a (m n) b ∩ areaMarks (mp n) (m n) s d) =
      (G ∩ H) ∩ E := by
    ext z
    simp only [G,H,E,ordinaryCompactComparison,tiltedExit,areaMarks,mem_inter_iff,mem_preimage,
      mem_ofPred_eq,b]
    tauto
  rw [reorder]
  exact price

#print axioms marked_caps
end KiwiLean.R007.Gaussian
