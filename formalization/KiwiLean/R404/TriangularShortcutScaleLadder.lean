import KiwiLean.R404.TriangularShortcutChooseScale

/-! R404 SHORTCUTS §3: choose the full scale ladder in advance and
prove the simultaneous many-scale simplification with summable
failure. Later displacement is bounded by the reserve at each
earlier scale. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology List

namespace KiwiLean.R404.Triangular

structure WellBudgetedShortcutScales (p : ℝ → Set.Icc (0 : ℝ) 1) (W Wguard γ : ℝ)
    (a e : ℕ → ℝ) where
  scale : ℕ → ShortcutScale
  chosenThreshold : ∀ j, (scale j).threshold = a j
  delta_le : ∀ j, (scale j).delta ≤ γ
  window : ∀ n, W+shortcutBudget scale n ≤ Wguard
  tail : ∀ i n, i < n →
    shortcutBudget scale n-shortcutBudget scale (i+1) ≤ (scale i).delta/4 ∧
    shortcutBudget scale n-shortcutBudget scale (i+1) ≤ γ/2 ∧
    shortcutBudget scale n-shortcutBudget scale (i+1) ≤ 8*(scale i).threshold
  failure : ∀ j, ∀ᶠ R in atTop, (siteLaw (p R)).real (shortcutScaleFailure R Wguard γ (scale j)) ≤ e j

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

theorem exists_wellBudgetedShortcutScales (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (raw : ShortcutPublishedInputs p q C β)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 < a j) (he : ∀ j, 0 < e j) :
    Nonempty (WellBudgetedShortcutScales p W Wguard γ a e) := by
  let V := Set.Ioi (0 : ℝ)
  let pick (j : ℕ) (u : V) := Classical.choose (exists_shortcutScale_under_budget p
    (hW.trans hWguard) hγ (ha j) hq hq₁ hC hβ (he j) (show 0 < ((1/2 : ℝ)^j/16)*(u : ℝ) by
      exact mul_pos (by positivity) u.property) raw)
  have hPick (j : ℕ) (u : V) :
      (pick j u).threshold = a j ∧ (pick j u).delta ≤ γ ∧
      (pick j u).cost ≤ ((1/2 : ℝ)^j/16)*(u : ℝ) ∧
      ∀ᶠ R in atTop, (siteLaw (p R)).real (shortcutScaleFailure R Wguard γ (pick j u)) ≤ e j := by
    exact Classical.choose_spec (exists_shortcutScale_under_budget p (hW.trans hWguard) hγ
      (ha j) hq hq₁ hC hβ (he j) (show 0 < ((1/2 : ℝ)^j/16)*(u : ℝ) by
        exact mul_pos (by positivity) u.property) raw)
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

theorem late_equilateral_paths_have_relaxed_shortcuts
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (raw : ShortcutPublishedInputs p q C β)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 < a j) (he : ∀ j, 0 < e j)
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
  obtain ⟨S⟩ := exists_wellBudgetedShortcutScales p hW hWguard hγ hq hq₁ hC hβ raw a e ha he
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

#print axioms exists_wellBudgetedShortcutScales
#print axioms late_equilateral_paths_have_relaxed_shortcuts

end KiwiLean.R404.Triangular
