import KiwiLean.R033.ExteriorStationaryRatio

/-! Translate the single-window equivalent to the original physical
clock and take its fourth power for centered coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem centered_window_price (F : FBM.{0} (1/2)) {m : ℕ} (hm : 4 ≤ m) :
    let Q := centeredWindow F m
    Q.μ.real (below Q.X (escapeWindow (terminalCut m)) (fun _ => 0)) =
      exteriorPrice F (terminalStart (terminalCut m) 0) (prefixCover (terminalCut m)) 0 := by
  intro Q
  let h := terminalCut m
  have hh : 2 ≤ h := by unfold h terminalCut; omega
  let l := terminalStart h 0
  let s := terminalShift h 0
  let R := PathLaw.translatedWindow (h:=h) Q 0
  obtain ⟨P,rep⟩ := exterior_price_rep F (terminalStart_wide hh 0) (terminalStart_cover h 0)
  rw [rep 0 continuous_const]
  refine Eq.trans ?_ (P.zero_below_unique R (Icc l 0)).symm
  change Q.μ.real _ = Q.μ.real _
  apply congrArg Q.μ.real
  ext w
  constructor
  · intro pass t ht
    have low : log 2 - s ≤ t := ht.1
    have high : t ≤ 0 := ht.2
    have eq : log ((h:ℝ)+2) = s := by unfold s terminalShift; rw [sub_zero]
    exact pass (t+s) ⟨by linarith only [low],by change t+s ≤ log ((h:ℝ)+2); linarith only [eq,high]⟩
  intro pass t ht
  have u := pass (t-s) ⟨sub_le_sub_right ht.1 s,by
    unfold s terminalShift
    change t - _ ≤ 0
    linarith only [ht.2]⟩
  change Q.X (t-s+s) w ≤ 0 at u
  rwa [sub_add_cancel] at u

theorem centered_single_ratio (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (d4 : ∀ n, 4 ≤ d n) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
      (centeredWindow F (d n)).μ.real (below (centeredWindow F (d n)).X
        (escapeWindow (terminalCut (d n))) (fun _ => 0)) /
      survival G.samples G.μ (log (terminalScale (d n)) - log 2)) atTop (𝓝 c) := by
  let h n := terminalCut (d n)
  have hh (n) : 2 ≤ h n := by
    have := d4 n
    unfold h terminalCut
    omega
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  obtain ⟨c,cp,lim⟩ := exterior_stationary_ratio F G
    (fun n => terminalStart_wide (hh n) 0) (fun n => terminalStart_cover (h n) 0)
    (terminalStart_small grow 0)
  refine ⟨c,cp,lim.congr ?_⟩
  intro n
  have eq : -terminalStart (h n) 0 = log (terminalScale (d n)) - log 2 := by
    rw [terminalStart,terminalShift,sub_zero,neg_sub]
    rfl
  rw [eq,centered_window_price F (d4 n)]

theorem centered_stationary_ratio (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (d4 : ∀ n, 4 ≤ d n) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => centeredBenchmark F (d n) /
      (survival G.samples G.μ (log (terminalScale (d n)) - log 2))^4) atTop (𝓝 c) := by
  obtain ⟨c,cp,lim⟩ := centered_single_ratio F G big d4
  refine ⟨c^4,pow_pos cp 4,(lim.pow 4).congr ?_⟩
  intro n
  exact div_pow ..

#print axioms centered_window_price
#print axioms centered_single_ratio
#print axioms centered_stationary_ratio
end KiwiLean.R033
