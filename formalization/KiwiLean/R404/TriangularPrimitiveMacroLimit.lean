import KiwiLean.R404.TriangularMacroBooleanTests

/-! Primitive compact disk/annulus decision couplings suffice for the
precise macroscopic interface of R404 (6). The denominator limit is
automatically positive from single-arm positivity, by exact disjoint
support. Only the primitive SHORTCUTS/GPS convergence remains an input. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

def compactAnnulusTest (R Kcut ν b : ℝ) (z : PhysicalPlane) : Set Config :=
  {ω | OpenBetweenIn ω (macroWindow R Kcut) (locatedDisk R z ν) (locatedExterior R z b)}

def compactPairTest (R Kcut δ : ℝ) (z w : PhysicalPlane) : Set Config :=
  {ω | OpenBetweenIn ω (macroWindow R Kcut) (locatedDisk R z δ) (locatedDisk R w δ)}

structure PrimitiveDiskTestCouplings {ι σ Z : Type*} [MeasurableSpace Z]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (ρ : Measure Z) (f : σ → NearCriticalMultipointPath z o lam) (Kcut b δ ν : ℝ) where
  arm : ι → Set Z
  pair : {i // i ≠ o} → Set Z
  outer : Set Z
  measurableArm : ∀ i, MeasurableSet (arm i)
  measurablePair : ∀ i, MeasurableSet (pair i)
  measurableOuter : MeasurableSet outer
  positiveArm : ∀ i, 0 < ρ.real (arm i)
  coupling : σ → ℝ → Measure (Config × Z)
  probability : ∀ j R, IsProbabilityMeasure (coupling j R)
  configMarginal : ∀ j R, MeasurePreserving Prod.fst (coupling j R) (siteLaw ((f j).p R))
  continuumMarginal : ∀ j R, MeasurePreserving Prod.snd (coupling j R) ρ
  armMismatch : ∀ j i, Tendsto (fun R : ℝ => (coupling j R).real
    (couplingMismatch (compactAnnulusTest R Kcut ν b (z i)) (arm i))) atTop (𝓝 0)
  pairMismatch : ∀ j i, Tendsto (fun R : ℝ => (coupling j R).real
    (couplingMismatch (compactPairTest R Kcut δ (z o) (z i.val)) (pair i))) atTop (𝓝 0)
  outerMismatch : ∀ j, Tendsto (fun R : ℝ => (coupling j R).real
    (couplingMismatch (boundedDiskExit R Kcut δ z o) outer)) atTop (𝓝 0)

private theorem eventual_macroWindow_measurable (Kcut : ℝ) {E : ℝ → Set Config}
    (h : ∀ R, ReadsColors (macroWindow R Kcut) (E R)) : ∀ᶠ R in atTop, MeasurableSet (E R) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (h R).measurableSet (finite_macroWindow hR Kcut)

theorem measureReal_joint_locatedDiskArms_eq_prod {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R ν b : ℝ} (hR : 0 < R) (z : ι → PhysicalPlane) (hνb : ν < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j)) :
    (siteLaw p).real (jointLocatedDiskArms R ν b z) =
      ∏ i, (siteLaw p).real (locatedDiskArm R (z i) ν b) :=
  siteLaw_iInter_eq_prod_of_disjoint_support p (fun i => locatedDisk R (z i) (b+R⁻¹))
    (fun _ _ hij => locatedDisk_disjoint (hDis hij))
    (fun i => finite_locatedDisk hR (z i) _) (fun i => locatedDiskArm R (z i) ν b)
    (fun i => readsColors_locatedDiskArm hR (z i) hνb)

theorem PrimitiveDiskTestCouplings.goodMultipointDiskRadii {ι σ Z : Type*} [Fintype ι] [Nontrivial ι]
    [Nonempty σ] [MeasurableSpace Z] {ρ : Measure Z} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {Kcut b₀ b δ ν : ℝ}
    (h : PrimitiveDiskTestCouplings ρ f Kcut b δ ν)
    (hν : 0 < ν) (hνδ : ν ≤ δ) (hδb : δ < b) (hb₀ : b < b₀)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0+b₀ < Kcut) :
    GoodMultipointDiskRadii f Kcut b δ ν := by
  have hνb := hνδ.trans_lt hδb
  have hb : 0 < b := hν.trans hνb
  have hδcut : δ < Kcut := by
    have H := hFar o
    rw [hz0,dist_self] at H
    linarith only [H,hδb,hb₀]
  have hFar' (i : ι) : dist (z i) 0+b ≤ Kcut := by linarith only [hFar i,hb₀]
  let A := ⋂ i, h.arm i
  let P := ⋂ i, h.pair i
  let O := h.outer
  have hA : MeasurableSet A := MeasurableSet.iInter h.measurableArm
  have hP : MeasurableSet P := MeasurableSet.iInter h.measurablePair
  have hArmIndividual (j : σ) (i : ι) : Tendsto (fun R : ℝ =>
      (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) ν b)) atTop (𝓝 (ρ.real (h.arm i))) := by
    let κ := h.coupling j
    let _ (R : ℝ) : IsProbabilityMeasure (κ R) := h.probability j R
    have hMeas := eventual_macroWindow_measurable Kcut (E := fun R => compactAnnulusTest R Kcut ν b (z i))
      (fun _ => readsColors_openBetweenIn _ _ _)
    apply (tendsto_measureReal_of_couplingMismatch κ (h.configMarginal j) (h.continuumMarginal j)
      hMeas (h.measurableArm i) (h.armMismatch j i)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have he := jointLocatedDiskArms_eq_bounded (ι := Unit) hR (fun _ => z i) hνb (fun _ => hFar' i)
    simp only [jointLocatedDiskArms,boundedDiskArms,iInter_const] at he
    rw [he]
    rfl
  have hTotal (j : σ) :
      Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R ν b z))
        atTop (𝓝 (ρ.real A)) ∧
      Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
        (jointLocatedDiskArms R ν b z ∩ euclideanProxyEvent R δ Kcut z o))
        atTop (𝓝 (ρ.real (A ∩ (P ∩ Oᶜ)))) := by
    let κ := h.coupling j
    let _ (R : ℝ) : IsProbabilityMeasure (κ R) := h.probability j R
    have ha : Tendsto (fun R : ℝ => (κ R).real (couplingMismatch (boundedDiskArms R Kcut ν b z) A)) atTop (𝓝 0) :=
      tendsto_couplingMismatch_iInter κ (h.armMismatch j)
    have hp : Tendsto (fun R : ℝ => (κ R).real (couplingMismatch (boundedDiskPairs R Kcut δ z o) P)) atTop (𝓝 0) :=
      tendsto_couplingMismatch_iInter κ (h.pairMismatch j)
    have ho : Tendsto (fun R : ℝ => (κ R).real (couplingMismatch (boundedDiskExit R Kcut δ z o)ᶜ Oᶜ))
        atTop (𝓝 0) := by
      simpa only [couplingMismatch_compl] using h.outerMismatch j
    have hn := tendsto_couplingMismatch_inter κ ha (tendsto_couplingMismatch_inter κ hp ho)
    have hMeasA := eventual_macroWindow_measurable Kcut (fun R => readsColors_boundedDiskArms R Kcut ν b z)
    have hMeasN : ∀ᶠ R in atTop, MeasurableSet
        (boundedDiskArms R Kcut ν b z ∩ (boundedDiskPairs R Kcut δ z o ∩ (boundedDiskExit R Kcut δ z o)ᶜ)) :=
      eventual_macroWindow_measurable Kcut fun R => by
        simpa only [union_self] using (readsColors_boundedDiskArms R Kcut ν b z).inter
          ((readsColors_boundedDiskPairs R Kcut δ z o).inter ((readsColors_boundedDiskExit R Kcut δ z o).compl))
    have hLimA := tendsto_measureReal_of_couplingMismatch κ (h.configMarginal j) (h.continuumMarginal j) hMeasA hA ha
    have hLimN := tendsto_measureReal_of_couplingMismatch κ (h.configMarginal j) (h.continuumMarginal j)
      hMeasN (hA.inter (hP.inter h.measurableOuter.compl)) hn
    refine ⟨hLimA.congr' ?_, hLimN.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [jointLocatedDiskArms_eq_bounded hR z hνb hFar']
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [joint_disk_macro_numerator_eq_bounded hR z o hz0 hνb hνδ hδcut hFar']
  let j : σ := Classical.choice inferInstance
  have hProd := tendsto_finsetProd Finset.univ (fun i _ => hArmIndividual j i)
  have he : (fun R : ℝ => ∏ i, (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) ν b)) =ᶠ[atTop]
      fun R => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R ν b z) := by
    filter_upwards [eventual_multipoint_arm_geometry (f j) (half_pos hb) (half_lt_self hb) hb₀ hSep]
      with R ⟨hR,_,hDis,_⟩
    exact (measureReal_joint_locatedDiskArms_eq_prod _ hR z hνb hDis).symm
  have hDen : ρ.real A = ∏ i, ρ.real (h.arm i) :=
    tendsto_nhds_unique (hTotal j).1 (hProd.congr' he)
  have hApos : 0 < ρ.real A := hDen ▸ Finset.prod_pos (fun i _ => h.positiveArm i)
  exact ⟨ρ.real (A ∩ (P ∩ Oᶜ)),ρ.real A,hApos,fun j => ⟨(hTotal j).2,(hTotal j).1⟩⟩

def CofinalPrimitiveDiskTestCouplings {ι σ Z : Type*} [MeasurableSpace Z]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (ρ : Measure Z) (f : σ → NearCriticalMultipointPath z o lam) (Kcut : ℝ) : Prop :=
  ∀ B > 0, ∃ b ∈ Ioo (0 : ℝ) B, ∀ D > 0, ∃ δ ∈ Ioo (0 : ℝ) D,
    ∀ N > 0, ∃ ν ∈ Ioo (0 : ℝ) N, Nonempty (PrimitiveDiskTestCouplings ρ f Kcut b δ ν)

theorem CofinalPrimitiveDiskTestCouplings.macroDiskLimits {ι σ Z : Type*} [Fintype ι] [Nontrivial ι]
    [Nonempty σ] [MeasurableSpace Z] {ρ : Measure Z} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {Kcut b₀ : ℝ}
    (h : CofinalPrimitiveDiskTestCouplings ρ f Kcut) (hb₀ : 0 < b₀) (hz0 : z o = 0)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0+b₀ < Kcut) :
    MultipointMacroDiskLimits f Kcut := by
  intro B hB
  obtain ⟨b,hb,hh⟩ := h (min B b₀) (lt_min hB hb₀)
  refine ⟨b,⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩,fun D hD => ?_⟩
  obtain ⟨δ,hδ,hh'⟩ := hh (min D b) (lt_min hD hb.1)
  refine ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩,fun N hN => ?_⟩
  obtain ⟨ν,hν,⟨hTest⟩⟩ := hh' (min N δ) (lt_min hN hδ.1)
  exact ⟨ν,⟨hν.1,hν.2.trans_le (min_le_left _ _)⟩,
    hTest.goodMultipointDiskRadii hν.1 (hν.2.trans_le (min_le_right _ _)).le
      (hδ.2.trans_le (min_le_right _ _)) (hb.2.trans_le (min_le_right _ _)) hz0 hSep hFar⟩

#print axioms PrimitiveDiskTestCouplings.goodMultipointDiskRadii
#print axioms CofinalPrimitiveDiskTestCouplings.macroDiskLimits

end KiwiLean.R404.Triangular
