import KiwiLean.R404.TriangularShortcutScaleLadder

/-! R404 SHORTCUTS §3 with fixed physical-scale inputs. All blocking
and BK tests are at thresholds at most one, and six-arm estimates
are used only with outer shortcut radius at most one. A global RSW
constant on unbounded physical scales is deliberately not assumed. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

structure ShortcutUnitPublishedInputs (p : ℝ → Set.Icc (0 : ℝ) 1) (q C β : ℝ) : Prop where
  blocking : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ᶠ R in atTop, ∀ c : Site,
    q ≤ (siteLaw (p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a))
  bk : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ᶠ R in atTop, ∀ c : Site,
    ShortcutOpenCrossingBK (p R) c (wideIntervalStep R a)
  six : ∀ δ η : ℝ, 0 < δ → 256*δ ≤ η → η ≤ 1 → ∀ᶠ R in atTop, ∀ c : Site,
    (siteLaw (p R)).real {ω | AnnularShortcutSixArms ω c (2*shortcutGridCells R δ+1) (shortcutTestCells R η)} ≤
      C * (((2*shortcutGridCells R δ+1 : ℕ) : ℝ)/(shortcutTestCells R η : ℝ))^(2+β)

theorem exists_shortcutScale_under_budget_of_unit (p : ℝ → Set.Icc (0 : ℝ) 1) {W γ a q C β ε b : ℝ}
    (hW : 0 < W) (hγ : 0 < γ) (ha : 0 < a) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (hb : 0 < b)
    (ha₁ : a ≤ 1) (raw : ShortcutUnitPublishedInputs p q C β) :
    ∃ s : ShortcutScale, s.threshold = a ∧ s.delta ≤ γ ∧ s.cost ≤ b ∧
      ∀ᶠ R in atTop, (siteLaw (p R)).real (shortcutScaleFailure R W γ s) ≤ ε := by
  obtain ⟨n,hn⟩ := eventual_physicalWideInterval_count_cap (fun _ : Unit => p)
    hW ha hq hq₁ (half_pos hε) (fun _ => raw.blocking a ⟨ha,ha₁⟩) (fun _ => raw.bk a ⟨ha,ha₁⟩)
  let η := min (a/4) (min W (min γ (b/((n : ℝ)+1))))
  have hη : 0 < η := lt_min (by positivity) (lt_min hW (lt_min hγ (by positivity)))
  have hηa : η ≤ a/4 := min_le_left _ _
  have hηW : η ≤ W := (min_le_right _ _).trans (min_le_left _ _)
  have hηγ : η ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : η ≤ b/((n : ℝ)+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCost : (n : ℝ)*η ≤ b := by
    have H := (le_div_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mp hηb
    linarith only [H,hη]
  let A := 25*C*(3 : ℝ)^(2+β)*(96*W/η)^2*(96/η)^β
  have hc : Continuous (fun δ : ℝ => A*δ^β) := continuous_const.mul (Real.continuous_rpow_const hβ.le)
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε/2) (half_pos hε)
  let δ := min (r/2) (η/256)
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδsmall : δ ≤ η/256 := min_le_right _ _
  have hErr : A*δ^β ≤ ε/2 := by
    have H := hr' (show dist δ 0 < r by simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ] using hδr)
    simp only [Real.dist_eq,Real.zero_rpow hβ.ne',mul_zero,sub_zero] at H
    exact (le_abs_self _).trans H.le
  let s : ShortcutScale := ⟨δ,a,η,n,hδ,ha,hη.le,by linarith only [hηa,ha]⟩
  have hRδ : ∀ᶠ R : ℝ in atTop, 1 ≤ R*δ := by
    have ht : Tendsto (fun R : ℝ => δ*R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id
    simpa only [mul_comm] using ht.eventually_ge_atTop (1 : ℝ)
  refine ⟨s,rfl,by linarith only [hδsmall,hηγ,hη],hCost,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),hRδ,hn (),raw.six δ η hδ (by linarith only [hδsmall]) (by linarith only [hηa,ha₁])]
    with R hR hMesh hCount hSix
  have hLocal := measureReal_euclideanBadShortcut_delta_power (p R) hR hδ hMesh hδsmall hηW hηγ
    (show η ≤ 16*a by linarith only [hηa,ha]) hC hβ hSix
  exact (measureReal_union_le _ _).trans ((add_le_add (hLocal.trans hErr) hCount).trans (by ring_nf; exact le_rfl))


private theorem shortcutBudget_tail_under_reserve (s : ℕ → ShortcutScale) {i j : ℕ} (hij : i ≤ j)
    {A : ℝ} (_hA : 0 ≤ A) (h : ∀ k ≥ i, (s k).cost ≤ ((1/2 : ℝ)^k/16)*A) :
    shortcutBudget s j-shortcutBudget s i ≤ A*((1/2 : ℝ)^i-(1/2 : ℝ)^j)/8 := by
  induction j generalizing i with
  | zero =>
    have H : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases H : i = j+1
    · subst i
      simp
    · have hI : i ≤ j := by omega
      have hh := ih hI h
      have hh' := h j hI
      rw [shortcutBudget_succ,pow_succ]
      nlinarith only [hh,hh']

private theorem shortcutBudget_tail_under_reserve' (s : ℕ → ShortcutScale) {i j : ℕ} (hij : i ≤ j)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ≥ i, (s k).cost ≤ ((1/2 : ℝ)^k/16)*A) :
    shortcutBudget s j-shortcutBudget s i ≤ A/8 := by
  refine (shortcutBudget_tail_under_reserve s hij hA h).trans ?_
  have hP : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ : 0 ≤ (1/2 : ℝ)^j := by positivity
  exact div_le_div_of_nonneg_right (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1/2 : ℝ)^i-(1/2 : ℝ)^j ≤ 1 by linarith only [hP,hQ]) hA)
    (by norm_num)

theorem exists_wellBudgetedShortcutScales_of_unit (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (raw : ShortcutUnitPublishedInputs p q C β)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha₁ : ∀ j, a j ≤ 1) (he : ∀ j, 0 < e j) :
    Nonempty (WellBudgetedShortcutScales p W Wguard γ a e) := by
  let V := Set.Ioi (0 : ℝ)
  let pick (j : ℕ) (u : V) := Classical.choose (exists_shortcutScale_under_budget_of_unit p
    (hW.trans hWguard) hγ (ha j) hq hq₁ hC hβ (he j) (show 0 < ((1/2 : ℝ)^j/16)*(u : ℝ) by
      exact mul_pos (by positivity) u.property) (ha₁ j) raw)
  have hPick (j : ℕ) (u : V) :
      (pick j u).threshold = a j ∧ (pick j u).delta ≤ γ ∧
      (pick j u).cost ≤ ((1/2 : ℝ)^j/16)*(u : ℝ) ∧
      ∀ᶠ R in atTop, (siteLaw (p R)).real (shortcutScaleFailure R Wguard γ (pick j u)) ≤ e j := by
    exact Classical.choose_spec (exists_shortcutScale_under_budget_of_unit p (hW.trans hWguard) hγ
      (ha j) hq hq₁ hC hβ (he j) (show 0 < ((1/2 : ℝ)^j/16)*(u : ℝ) by
        exact mul_pos (by positivity) u.property) (ha₁ j) raw)
  let next (j : ℕ) (u : V) : V :=
    ⟨min (u : ℝ) (min (pick j u).delta (pick j u).threshold),
      lt_min u.property (lt_min (pick j u).delta_pos (pick j u).threshold_pos)⟩
  let init : V := ⟨min γ (Wguard-W),lt_min hγ (sub_pos.mpr hWguard)⟩
  let reserve : ℕ → V := Nat.rec init next
  let s (j : ℕ) := pick j (reserve j)
  have hV (j : ℕ) : (reserve (j+1)).val = min (reserve j).val (min (s j).delta (s j).threshold) := by
    change (next j (reserve j)).val = _
    rfl
  have hMono : Antitone (fun j => (reserve j).val) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [hV]
    exact min_le_left _ _
  have hPick' (j : ℕ) : (s j).cost ≤ ((1/2 : ℝ)^j/16)*(reserve j).val := (hPick j (reserve j)).2.2.1
  have hReserve (j : ℕ) : (reserve j).val ≤ γ :=
    (hMono (Nat.zero_le j)).trans (min_le_left _ _)
  have hTot (n : ℕ) : shortcutBudget s n ≤ ((reserve 0).val/8) := by
    have H := shortcutBudget_tail_under_reserve' s (Nat.zero_le n) (reserve 0).property.le
      (fun j _ => (hPick' j).trans (mul_le_mul_of_nonneg_left (hMono (Nat.zero_le j)) (by positivity)))
    simpa only [shortcutBudget_zero,sub_zero] using H
  refine ⟨⟨s,fun j => (hPick j (reserve j)).1,fun j => (hPick j (reserve j)).2.1,?_,?_,
    fun j => (hPick j (reserve j)).2.2.2⟩⟩
  · intro n
    have H : (reserve 0).val ≤ Wguard-W := min_le_right _ _
    have hPos : 0 < (reserve 0).val := (reserve 0).property
    linarith only [H,hTot n,hPos]
  · intro i n hin
    have H := shortcutBudget_tail_under_reserve' s (Nat.succ_le_of_lt hin) (reserve (i+1)).property.le
      (fun j hj => (hPick' j).trans (mul_le_mul_of_nonneg_left (hMono hj) (by positivity)))
    have hd : (reserve (i+1)).val ≤ (s i).delta := by
      rw [hV]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have ha' : (reserve (i+1)).val ≤ (s i).threshold := by
      rw [hV]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith only [H,hd,(s i).delta_pos],by linarith only [H,hReserve (i+1),hγ],
      by linarith only [H,ha',(s i).threshold_pos]⟩

theorem late_equilateral_paths_have_relaxed_shortcuts_of_unit
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (raw : ShortcutUnitPublishedInputs p q C β)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha₁ : ∀ j, a j ≤ 1) (he : ∀ j, 0 < e j)
    (hSum : Summable e) (hE : ∑' j, e j ≤ ε) :
    ∃ (s : ℕ → ShortcutScale) (J : ℝ → ℕ), (∀ j, (s j).threshold = a j) ∧ Tendsto J atTop atTop ∧
      ∀ᶠ R in atTop,
      (siteLaw (p R)).real (⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)) ≤ ε ∧
      ∀ ω ∉ (⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)),
        ∀ x y, ∀ w : latticeWalkGraph.Walk x y, w.IsPath →
          (∀ z ∈ w.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W) →
          ∃ v : latticeWalkGraph.Walk x y, v.IsPath ∧
            (∀ z ∈ v.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ Wguard) ∧
            ∀ i < J R, ¬EquilateralShortcutViolation R ((s i).delta/2) (2*γ) (2*a i) v := by
  obtain ⟨S⟩ := exists_wellBudgetedShortcutScales_of_unit p hW hWguard hγ hq hq₁ hC hβ raw a e ha ha₁ he
  obtain ⟨J,hLim,hDone⟩ := exists_late_multiscale_chain_outside_budget (p := p) S.scale e S.window
    (fun j => (he j).le) hSum hE S.failure
  refine ⟨S.scale,J,S.chosenThreshold,hLim,?_⟩
  filter_upwards [hDone] with R ⟨hErr,hChain⟩
  refine ⟨hErr,fun ω hω x y w hw hOpen => ?_⟩
  obtain ⟨M,_⟩ := hChain ω hω x y w hw hOpen
  refine ⟨M.path (J R),M.simple _ le_rfl,fun z hz => ?_,fun i hi => ?_⟩
  · obtain ⟨Hz₁,Hz₂⟩ := M.openBound (J R) le_rfl z hz
    exact ⟨Hz₁,Hz₂.trans (S.window _)⟩
  · obtain ⟨hd,hγ',ha'⟩ := S.tail i (J R) hi
    simpa only [S.chosenThreshold] using M.final_clean_relaxed hγ hi (S.delta_le i) hd hγ' ha'


#print axioms exists_wellBudgetedShortcutScales_of_unit
#print axioms late_equilateral_paths_have_relaxed_shortcuts_of_unit

end KiwiLean.R404.Triangular
