import KiwiLean.R404.TriangularCylinderBK
import KiwiLean.R404.TriangularShortcutUnitScales
import KiwiLean.R404.TriangularFisherActualEnvelope

/-! R404: ordinary BK on both literal path events in the proof.
A first-hit prefix puts the unrestricted shortcut crossing in its finite
box; the FISHER rectangle already comes with exact finite support.
No BK premise is needed in the shortcut and FISHER input constructors. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

/-- Clip at the first contact with a closed lattice-box boundary,
including a walk that already starts on the boundary. -/
theorem Walk.first_boundary_prefix {U : Set Site} {c x y : Site} {r : ℕ}
    (h : Walk U x y) (hx : x ∈ boxAround c r) (hy : r ≤ latticeDist c y) :
    ∃ z, latticeDist c z = r ∧ Walk (U ∩ boxAround c r) x z := by
  by_cases hxr : latticeDist c x = r
  · exact ⟨x, hxr, Walk.refl ⟨h.1, hx⟩⟩
  let D := {z | latticeDist c z < r}
  have hxD : x ∈ D := lt_of_le_of_ne hx hxr
  rcases h.stay_or_first_exit hxD with hStay | ⟨u, v, hu, huv, hv, hvD⟩
  · exact (not_lt_of_ge hy (Walk.target_mem hStay).2).elim
  · have huD : latticeDist c u < r := (Walk.target_mem hu).2
    have H := (latticeDist_triangle c u v).trans
      (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one huv))
    have hvr : latticeDist c v = r := by
      have hv' : r ≤ latticeDist c v := Nat.le_of_not_gt (show ¬ latticeDist c v < r from hvD)
      omega
    exact ⟨v, hvr, (hu.mono (inter_subset_inter Subset.rfl (fun _ hz => Nat.le_of_lt hz))).tail
      huv ⟨hv, hvr.le⟩⟩

private theorem shortcutOpenCrossing_read (c : Site) (s : ℕ) :
    ReadsColors (boxAround c (8*s)) (shortcutOpenCrossing c s) := by
  intro ω ω' h
  have H (a b : Config) (hab : Set.EqOn a b (boxAround c (8*s))) :
      a ∈ shortcutOpenCrossing c s →
        b ∈ shortcutOpenCrossing c s := by
    rintro ⟨x, hx, y, hy, hw⟩
    have hx' : x ∈ boxAround c (8*s) := by
      change latticeDist c x ≤ 8*s
      have : latticeDist c x ≤ s := hx
      omega
    have hy' : latticeDist c y = 8*s := hy
    obtain ⟨z, hz, hW⟩ := hw.first_boundary_prefix hx' (show 8*s ≤ latticeDist c y from hy'.symm.le)
    exact ⟨x, hx, z, hz, hW.mono (fun u hu => (hab hu.2).symm.trans hu.1)⟩
  exact ⟨H ω ω' h, H ω' ω h.symm⟩

private theorem shortcutOpenCrossing_increasing (c : Site) (s : ℕ) :
    IncreasingColors (shortcutOpenCrossing c s) := by
  rintro ω ω' ⟨x, hx, y, hy, hw⟩ h
  exact ⟨x, hx, y, hy, hw.mono (fun z hz => h z hz)⟩

theorem repeatedShortcutOpenCrossing_subset_BK (c : Site) (s n : ℕ) :
    repeatedShortcutOpenCrossing c s n ⊆ repeatedColorOccurrence (shortcutOpenCrossing c s) n := by
  rintro ω ⟨A⟩
  refine ⟨A.region, A.disjoint, ?_⟩
  intro i ω' h
  refine ⟨A.source i, A.starts i, A.target i, A.ends i, (A.walk i).mono ?_⟩
  intro z hz
  exact (h hz).trans (A.colored i hz).1

theorem shortcutOpenCrossingBK (p : Set.Icc (0 : ℝ) 1) (c : Site) (s : ℕ) :
    ShortcutOpenCrossingBK p c s := by
  intro n
  exact (measureReal_mono (repeatedShortcutOpenCrossing_subset_BK c s n)).trans
    (siteLaw_BK_repeated p (finite_boxAround c (8*s)) (shortcutOpenCrossing_read c s)
      (shortcutOpenCrossing_increasing c s) n)

private theorem openHorizontalCrossing_read (s : ℕ) :
    ReadsColors (attachmentRectangle s) (openHorizontalCrossing s) := by
  intro a b hab
  have H (a b : Config) (h : Set.EqOn a b (attachmentRectangle s)) :
      a ∈ openHorizontalCrossing s → b ∈ openHorizontalCrossing s := by
    rintro ⟨r, hr⟩
    refine ⟨r, fun z hz => ?_⟩
    have hz' : z ∈ attachmentRectangle s := by
      obtain ⟨k, rfl⟩ := hz
      exact r.inside k
    exact (h hz').symm.trans (hr hz)
  exact ⟨H a b hab, H b a hab.symm⟩

private theorem openHorizontalCrossing_increasing (s : ℕ) :
    IncreasingColors (openHorizontalCrossing s) := by
  rintro a b ⟨r, hr⟩ h
  exact ⟨r, fun z hz => h z (hr hz)⟩

theorem disjointHorizontalCrossings_subset_BK (s n : ℕ) :
    disjointHorizontalCrossings s n ⊆ repeatedColorOccurrence (openHorizontalCrossing s) n := by
  rintro ω ⟨r, hr, hd⟩
  refine ⟨fun i => (r i).vertices, hd, ?_⟩
  intro i ω' h
  exact ⟨r i, fun z hz => (h hz).trans (hr i hz)⟩

theorem horizontalCrossingBK (s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    HorizontalCrossingBK s p := by
  intro n _
  exact (measureReal_mono (disjointHorizontalCrossings_subset_BK s n)).trans
    (siteLaw_BK_repeated p (finite_attachmentRectangle s) (openHorizontalCrossing_read s)
      (openHorizontalCrossing_increasing s) n)

theorem ShortcutUnitPublishedInputs.of_blocking_six {p : ℝ → Set.Icc (0 : ℝ) 1} {q C β : ℝ}
    (blocking : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ᶠ R in atTop, ∀ c : Site,
      q ≤ (siteLaw (p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a)))
    (six : ∀ δ η : ℝ, 0 < δ → 256*δ ≤ η → η ≤ 1 → ∀ᶠ R in atTop, ∀ c : Site,
      (siteLaw (p R)).real {ω | AnnularShortcutSixArms ω c (2*shortcutGridCells R δ+1) (shortcutTestCells R η)} ≤
        C * (((2*shortcutGridCells R δ+1 : ℕ) : ℝ)/(shortcutTestCells R η : ℝ))^(2+β)) :
    ShortcutUnitPublishedInputs p q C β :=
  ⟨blocking, fun a _ => Filter.Eventually.of_forall (fun R c =>
    shortcutOpenCrossingBK (p R) c (wideIntervalStep R a)), six⟩

open RectangleCrossing in
theorem FisherPublishedInputs.of_arm_shield_blocker_strip {s t₀ : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {K k cShield c₀ c₁ c₂ c₃ : ℝ}
    (upper : ∀ L : ℕ, 0 < L → L ≤ 4*s →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (lower : ∀ L : ℕ, 0 < L → L ≤ 4*s →
      k * (L : ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω})
    (shield : ∀ t : ℕ, t₀ ≤ t → 480*t ≤ s → ∀ z, cShield ≤ (siteLaw p).real (closedCircuitRSWEvent z t))
    (blocker : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (strip : ∀ (t : ℕ) (ht : 0 < t) (_ht' : t₀ ≤ t) (hlarge : 480*t ≤ s)
      (T : CrossingTrace s), (canonicalCrossing T).PreparedRSW ht hlarge
        (spacedStripColumns ht hlarge) p c₁ c₂ c₃) :
    FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ :=
  ⟨upper, lower, shield, blocker, horizontalCrossingBK s p, strip⟩

#print axioms Walk.first_boundary_prefix
#print axioms shortcutOpenCrossingBK
#print axioms horizontalCrossingBK
#print axioms ShortcutUnitPublishedInputs.of_blocking_six
#print axioms FisherPublishedInputs.of_arm_shield_blocker_strip

end KiwiLean.R404.Triangular
