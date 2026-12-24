import KiwiLean.R404.CutoffCoarseGuard

/-! # The loss in coarse deletion is negligible for every robust predecessor -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

theorem coarse_scales {γ η ρ e a : ℝ} (pos : 0 < ρ) (ap : 0 < a) (gp : 0 < γ)
    (tiny : γ < a/2) (small : a ≤ ρ/32) (ae : a ≤ e) (spaced : a ≤ η/4) :
    ∀ᶠ R : ℝ in atTop, (4/3 + 2*((⌊a*R⌋₊+⌊γ*R⌋₊:ℕ):ℝ))/R < ρ/2 ∧
      1 ≤ ⌊γ*R⌋₊ ∧ ⌊γ*R⌋₊ + 1 < ⌊a*R⌋₊ ∧ ⌊a*R⌋₊ ≤ microRadius e R ∧
      ⌊a*R⌋₊ + ⌊γ*R⌋₊ ≤ ⌊η*R⌋₊ := by
  filter_upwards [floor_pair ap gp tiny,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (8/ρ)] with R size rp big
  have large := (div_lt_iff₀ pos).mp big
  have t := Nat.floor_le (mul_nonneg ap.le rp.le)
  have r := Nat.floor_le (mul_nonneg gp.le rp.le)
  have l := mul_lt_mul_of_pos_right tiny rp
  refine ⟨?_,size.1,size.2.1,(Nat.floor_mono
    (mul_le_mul_of_nonneg_right ae rp.le)).trans (le_max_right _ _),Nat.le_floor ?_⟩
  · rw [div_lt_iff₀ rp,Nat.cast_add]
    linarith only [large,t,r,l,mul_le_mul_of_nonneg_right small rp.le]
  · rw [Nat.cast_add]
    linarith only [t,r,l,mul_le_mul_of_nonneg_right spaced rp.le,mul_pos ap rp]

theorem coarse_upper {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e C : ℝ} (ep : 0 < e) (cp : 0 < C) (S : Finset Index)
    {x y : ℝ} (xp : 0 < x) (xy : x < y) (y1 : y < 1)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ F : Finset Site,
      touch S x i ⊆ F → (F.card:ℝ) ≤ C*(meshRadius i)^2 →
      actual e S x i ≤ coarseProb F e γ S y i + ENNReal.ofReal ε := by
  obtain ⟨ρ,rp,guard⟩ := robust_cells S xp xy y1
  obtain ⟨η,near,hp⟩ := ((close_rare dp order ep cp (half_pos pos)).and
    (show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin)).exists
  let a := min e (min (η/4) (ρ/32))
  have ap : 0 < a := by unfold a;positivity
  have small : a ≤ ρ/32 := (min_le_right _ _).trans (min_le_right _ _)
  have spaced : a ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  filter_upwards [self_mem_nhdsWithin,fifth_rare dp order ap cp (half_pos pos),
    (eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds] with γ gp rare tiny
  have ss := coarse_scales rp ap gp tiny small (min_le_left _ _) spaced
  filter_upwards [mesh_big.eventually near, mesh_big.eventually rare,
    mesh_big.eventually ss] with i right left size
  intro F sub count
  rw [actual_eq e sub]
  let R := meshRadius i
  let n := microRadius e R
  let m := ⌊η*R⌋₊
  let r := ⌊γ*R⌋₊
  let t := ⌊a*R⌋₊
  have pr := right F count
  rw [badPair,← map_measureReal_apply (frame_preserving _).measurable (measurable_collision ..),
    (frame_preserving _).map_eq] at pr
  have price : (pairMeasure R).real (collision F m n ∪ extras F r t) ≤ ε :=
    (measureReal_union_le ..).trans ((add_le_add pr (left F count)).trans_eq (add_halves ε))
  have aux : after F n ⁻¹' simultaneous S x i ⊆
      (coarse F n r ⁻¹' simultaneous S y i) ∪ (collision F m n ∪ extras F r t) := by
    intro p h
    apply or_iff_not_imp_right.mpr
    intro no
    obtain ⟨fine,rpos,wide,tn,gap⟩ := size
    exact guard i F n m r t p fine rpos wide tn gap (fun bad => no (.inl bad))
      (fun bad => no (.inr bad)) h
  refine (measure_mono aux).trans ((measure_union_le ..).trans (add_le_add le_rfl ?_))
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal price

#print axioms coarse_upper
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
