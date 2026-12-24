import KiwiLean.R404.Dec23PlaneWeakJoint
import KiwiLean.R404.TriangularShortcutWeakMacro
/-! Full-plane all-k ordinary disk proxies in a single fixed signed state
require no cutoff-goodness, normalizing parameter at the origin, or
joint microscopic many-point limit assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology symmDiff BigOperators
universe u

theorem good_plane_radii_of_tests
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutWeakMacroInputs D ν f)
    {b δ a b₀ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ < b)
    (hb : b < b₀) (hbPort : b < raw.maxArmRadius)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure State).real (D.limitPair (z o) (z i.val) r)) δ)
    : GoodPlaneDiskRadii f b δ a := by
  classical
  let LA := ⋂ i, D.limitAnnulus (z i) a b
  let LP := ⋂ i : {i // i ≠ o}, D.limitPair (z o) (z i.val) δ
  have haB : a < b := haδ.trans_lt hδb
  have hδ : 0 < δ := ha.trans_le haδ
  have hSeq (j : σ) (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop) :
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real (jointLocatedDiskArms (R n) a b z)) atTop (𝓝 ((ν : Measure State).real LA)) ∧
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real
        (jointLocatedDiskArms (R n) a b z ∩ radialLinks (R n) δ z o)) atTop
        (𝓝 ((ν : Measure State).real (LA ∩ LP))) := by
    obtain ⟨q,C,β,hq,hq₁,hC,hβ,H⟩ := raw.ordinary j
    exact weak_plane_joint raw.encoding ν hR₀ hR (raw.cofinal j R hR₀ hR)
      raw.straighten hq hq₁ hC hβ H z o ha haδ haB
      (fun i => by have h := hSep (Ne.symm i.property); linarith only [h,hδb,hb,hδ])
      hArmGood hPairGood
  have hA (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z))
      atTop (𝓝 ((ν : Measure State).real LA)) :=
    shortcut_tendsto_atTop_of_positive_sequences (fun R hp hR => (hSeq j R hp hR).1)
  have hN (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R a b z ∩ radialLinks R δ z o))
      atTop (𝓝 ((ν : Measure State).real (LA ∩ LP))) :=
    shortcut_tendsto_atTop_of_positive_sequences (fun R hp hR => (hSeq j R hp hR).2)
  let j : σ := Classical.choice inferInstance
  have hOne (i : ι) := raw.annulusLower j i a b ha haB hbPort
  choose c hc hLower using hOne
  have hProd : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  have ht : ∀ᶠ R : ℝ in atTop, (∏ i, c i) ≤ (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z) := by
    have hAll := eventually_all.2 hLower
    have hGeom := eventual_multipoint_arm_geometry (f j) (half_pos (ha.trans haB))
      (half_lt_self (ha.trans haB)) hb hSep
    filter_upwards [hAll,hGeom] with R hn ⟨hR,_,hDis,_⟩
    rw [measureReal_joint_locatedDiskArms_eq_prod _ hR z haB hDis]
    exact Finset.prod_le_prod₀ (fun i _ => (hc i).le) (fun i _ => hn i)
  have hPos : 0 < (ν : Measure State).real LA := hProd.trans_le (ge_of_tendsto (hA j) ht)
  exact ⟨_,_,hPos,fun j => ⟨hN j,hA j⟩⟩


private theorem exists_shortcut_good_radius {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume : Measure ℝ), P r) {a b : ℝ} (h : a < b) :
    ∃ r ∈ Ioo a b, P r := by
  by_contra! hNo
  have H := hP.mono (fun x hx hxI => hNo x hxI hx)
  have H₀ : (volume : Measure ℝ) (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.2 H
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at H₀
  exact (not_le_of_gt (sub_pos.mpr h)) H₀

theorem plane_law_of_weak_state
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutWeakMacroInputs D ν f)
    {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    : PlaneDiskLaw f := by
  have hAllB : ∀ᵐ b ∂(volume : Measure ℝ), ∀ i, ∀ᵐ r ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) r b :=
    ae_all_iff.2 (fun i => D.ae_good_annulus_radii (z i) (ν : Measure State))
  have hAllPair : ∀ᵐ δ ∂(volume : Measure ℝ), ∀ i : {i // i ≠ o},
      ShortcutRightGood (fun r => (ν : Measure State).real (D.limitPair (z o) (z i.val) r)) δ :=
    ae_all_iff.2 (fun i => D.ae_good_pair_radii (z o) (z i.val) (ν : Measure State))
  intro B hB
  obtain ⟨b,hb,hbG⟩ := exists_shortcut_good_radius hAllB
    (lt_min hB (lt_min hb₀ raw.maxArmRadius_pos))
  have hb₀' : b < b₀ := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbPort : b < raw.maxArmRadius := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩,fun E hE => ?_⟩
  obtain ⟨δ,hδ,hδPair⟩ := exists_shortcut_good_radius hAllPair (lt_min hE hb.1)
  have hδb : δ < b := hδ.2.trans_le (min_le_right _ _)
  refine ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩,fun N hN => ?_⟩
  have haGood : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i,
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) r b := ae_all_iff.2 hbG
  obtain ⟨a,ha,haG⟩ := exists_shortcut_good_radius haGood (lt_min hN hδ.1)
  exact ⟨a,⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩,
    good_plane_radii_of_tests raw ha.1 (ha.2.trans_le (min_le_right _ _)).le hδb hb₀'
      hbPort hSep haG hδPair⟩


#print axioms good_plane_radii_of_tests
#print axioms plane_law_of_weak_state
end KiwiLean.R404.Triangular.PlaneFusion
