import KiwiLean.R404.TriangularShortcutRetention

/-! R404 SHORTCUTS §3: arbitrary finite multiscale simplifying
chains. Each stage finishes at its own scale; order-preserving
displacements add, so the final path retains all earlier bounds
at relaxed radii under the displayed tail budget. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators List

namespace KiwiLean.R404.Triangular

structure ShortcutScale where
  delta : ℝ
  threshold : ℝ
  radius : ℝ
  cap : ℕ
  delta_pos : 0 < delta
  threshold_pos : 0 < threshold
  radius_nonneg : 0 ≤ radius
  short : 2*radius < threshold

def ShortcutScale.cost (s : ShortcutScale) : ℝ := (s.cap : ℝ)*s.radius

theorem ShortcutScale.cost_nonneg (s : ShortcutScale) : 0 ≤ s.cost :=
  mul_nonneg (by positivity) s.radius_nonneg

def shortcutBudget (s : ℕ → ShortcutScale) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (s i).cost

@[simp] theorem shortcutBudget_zero (s : ℕ → ShortcutScale) : shortcutBudget s 0 = 0 := by
  simp [shortcutBudget]

theorem shortcutBudget_succ (s : ℕ → ShortcutScale) (j : ℕ) :
    shortcutBudget s (j+1) = shortcutBudget s j+(s j).cost := Finset.sum_range_succ _ _

theorem shortcutBudget_mono (s : ℕ → ShortcutScale) : Monotone (shortcutBudget s) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [shortcutBudget_succ]
  exact le_add_of_nonneg_right (s j).cost_nonneg

theorem euclideanBadShortcutEvent_mono_window {R W W' δ γ a η : ℝ} (h : W ≤ W') :
    euclideanBadShortcutEvent R W δ γ a η ⊆ euclideanBadShortcutEvent R W' δ γ a η := by
  rintro ω ⟨x,y,p,k,l,m,n,hPath,hOpen,hk,hkl,hl,hkm,hml,hkn,hnl,hNorm,hNear,hX,hY,hFar,hNo⟩
  exact ⟨x,y,p,k,l,m,n,hPath,hOpen,hk,hkl,hl,hkm,hml,hkn,hnl,hNorm.trans h,hNear,hX,hY,hFar,hNo⟩

structure EquilateralShortcutChain (ω : Config) (R W γ : ℝ) (s : ℕ → ShortcutScale)
    (N : ℕ) (x y : Site) where
  path : ℕ → latticeWalkGraph.Walk x y
  simple : ∀ j ≤ N, (path j).IsPath
  openBound : ∀ j ≤ N, ∀ z ∈ (path j).support,
    z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W+shortcutBudget s j
  stepClean : ∀ j < N, ¬EquilateralShortcutViolation R (s j).delta γ (s j).threshold (path (j+1))
  stepWithin : ∀ j < N, OrderedListWithin ((path (j+1)).support.map (scaledEquilateral R))
    ((path j).support.map (scaledEquilateral R)) (s j).cost

theorem exists_equilateral_multiscale_chain {ω : Config} {R W Wguard γ : ℝ}
    (hR : 0 < R) (s : ℕ → ShortcutScale) (N : ℕ)
    (hBudget : W+shortcutBudget s N ≤ Wguard)
    (hMesh : ∀ j < N, R⁻¹ ≤ (s j).threshold)
    (hGood : ∀ j < N, ω ∉ euclideanBadShortcutEvent R Wguard (s j).delta γ (16*(s j).threshold) (s j).radius)
    (hCap : ∀ j < N, ω ∉ manyPhysicalWideIntervals R Wguard (s j).threshold (s j).cap)
    {x y : Site} (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W) :
    ∃ C : EquilateralShortcutChain ω R W γ s N x y, C.path 0 = p := by
  let State (j : ℕ) := {q : latticeWalkGraph.Walk x y // q.IsPath ∧ ∀ z ∈ q.support,
    z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W+shortcutBudget s j}
  let cert (j : ℕ) (u : State j) (v : State (j+1)) : Prop :=
    ¬EquilateralShortcutViolation R (s j).delta γ (s j).threshold v.val ∧
    OrderedListWithin (v.val.support.map (scaledEquilateral R)) (u.val.support.map (scaledEquilateral R)) (s j).cost
  have goodStep (j : ℕ) (hj : j < N) (u : State j) : ∃ v : State (j+1), cert j u v := by
    have hW : W+shortcutBudget s (j+1) ≤ Wguard :=
      (add_le_add_right (shortcutBudget_mono s (Nat.succ_le_of_lt hj)) W).trans hBudget
    have hGood' := fun h => hGood j hj (euclideanBadShortcutEvent_mono_window hW h)
    have hWindow : ∀ z ∈ u.val.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ Wguard :=
      fun z hz => ⟨(u.property.2 z hz).1,(u.property.2 z hz).2.trans
        ((add_le_add_right (shortcutBudget_mono s hj.le) W).trans hBudget)⟩
    have hLim := (euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals u.val u.property.1 hWindow (hCap j hj)).le
    have hNorm (z : Site) (hz : z ∈ u.val.support) :
        ‖scaledEquilateral R z‖ ≤ W+shortcutBudget s (j+1)-((s j).cap : ℝ)*(s j).radius := by
      rw [shortcutBudget_succ,ShortcutScale.cost,← add_assoc,add_sub_cancel_right]
      exact (u.property.2 z hz).2
    obtain ⟨v,hvPath,hvOpen,hvClean,hClose⟩ := exists_equilateral_simplified_at_scale hR
      (s j).threshold_pos (s j).radius_nonneg (hMesh j hj) (s j).short (W := W+shortcutBudget s (j+1))
      hGood' u.val u.property.1 (fun z hz => (u.property.2 z hz).1) hLim hNorm
    have hvNorm (z : Site) (hz : z ∈ v.support) :
        ‖scaledEquilateral R z‖ ≤ W+shortcutBudget s (j+1) := by
      obtain ⟨f,hf,_,hd⟩ := hClose
      obtain ⟨i,hi,hi'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      have hfi := hf i (show i < (v.support.map (scaledEquilateral R)).length by
        rw [List.length_map,v.length_support]; omega)
      have hd' := hd i (show i < (v.support.map (scaledEquilateral R)).length by
        rw [List.length_map,v.length_support]; omega)
      have hfi' : f i ≤ u.val.length := by
        rw [List.length_map,u.val.length_support] at hfi
        omega
      rw [v.shortcutListPoint_map_support _ hi',hi,u.val.shortcutListPoint_map_support _ hfi',dist_eq_norm] at hd'
      have hn := (u.property.2 _ (u.val.getVert_mem_support (f i))).2
      have hT := norm_add_le (scaledEquilateral R z-scaledEquilateral R (u.val.getVert (f i)))
        (scaledEquilateral R (u.val.getVert (f i)))
      rw [sub_add_cancel] at hT
      rw [shortcutBudget_succ,ShortcutScale.cost]
      linarith only [hd',hn,hT]
    exact ⟨⟨v,hvPath,fun z hz => ⟨hvOpen z hz,hvNorm z hz⟩⟩,hvClean,hClose⟩
  let step (j : ℕ) (u : State j) : State (j+1) :=
    if hj : j < N then Classical.choose (goodStep j hj u) else
      ⟨u.val,u.property.1,fun z hz => ⟨(u.property.2 z hz).1,
        (u.property.2 z hz).2.trans
          (add_le_add_right (shortcutBudget_mono s (Nat.le_succ j)) W)⟩⟩
  let init : State 0 := ⟨p,hPath,fun z hz => by simpa only [shortcutBudget_zero,add_zero] using hOpen z hz⟩
  let seq : ∀ j : ℕ, State j := Nat.rec init step
  have hStep (j : ℕ) (hj : j < N) : cert j (seq j) (seq (j+1)) := by
    have he : seq (j+1) = Classical.choose (goodStep j hj (seq j)) := by
      change step j (seq j) = _
      exact dite_eq_left hj
    rw [he]
    exact Classical.choose_spec (goodStep j hj (seq j))
  exact ⟨⟨fun j => (seq j).val,fun j _ => (seq j).property.1,fun j _ => (seq j).property.2,
    fun j hj => (hStep j hj).1,fun j hj => (hStep j hj).2⟩,rfl⟩

theorem EquilateralShortcutChain.within_earlier {ω : Config} {R W γ : ℝ} {s : ℕ → ShortcutScale}
    {N : ℕ} {x y : Site} (C : EquilateralShortcutChain ω R W γ s N x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    OrderedListWithin ((C.path j).support.map (scaledEquilateral R))
      ((C.path i).support.map (scaledEquilateral R)) (shortcutBudget s j-shortcutBudget s i) := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simpa only [sub_self] using OrderedListWithin.refl _
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      simpa only [sub_self] using OrderedListWithin.refl _
    · have hJ : j < N := by omega
      have hI : i ≤ j := by omega
      have H := (C.stepWithin j hJ).trans (ih hI hJ.le)
      rw [shortcutBudget_succ,show shortcutBudget s j+(s j).cost-shortcutBudget s i =
        (s j).cost+(shortcutBudget s j-shortcutBudget s i) by ring]
      exact H

theorem EquilateralShortcutChain.final_clean_relaxed {ω : Config} {R W γ : ℝ} {s : ℕ → ShortcutScale}
    {N : ℕ} {x y : Site} (C : EquilateralShortcutChain ω R W γ s N x y)
    (hγ : 0 < γ) {i : ℕ} (hi : i < N) (hδγ : (s i).delta ≤ γ)
    (hδTail : shortcutBudget s N-shortcutBudget s (i+1) ≤ (s i).delta/4)
    (hγTail : shortcutBudget s N-shortcutBudget s (i+1) ≤ γ/2)
    (haTail : shortcutBudget s N-shortcutBudget s (i+1) ≤ 8*(s i).threshold) :
    ¬EquilateralShortcutViolation R ((s i).delta/2) (2*γ) (2*(s i).threshold) (C.path N) := by
  exact no_equilateralShortcutViolation_of_orderedWithin hγ (s i).threshold_pos
    (by linarith only [hδTail]) (by linarith only [hγTail,hγ])
    (by linarith only [haTail]) (by linarith only [hδγ,hγTail,hγ])
    (C.path (i+1)) (C.path N) (C.within_earlier (Nat.succ_le_of_lt hi) le_rfl) (C.stepClean i hi)

#print axioms exists_equilateral_multiscale_chain
#print axioms EquilateralShortcutChain.final_clean_relaxed

end KiwiLean.R404.Triangular
