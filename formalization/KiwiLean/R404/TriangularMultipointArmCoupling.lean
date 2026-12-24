import KiwiLean.R404.TriangularConditionedBlockProduct
import KiwiLean.R404.TriangularInsideOutCouplingPower
import KiwiLean.R404.TriangularMultipointCircuitError

/-! R404 PROOF §3: reassemble the independently conditioned,
disjoint literal microscopic neighborhoods and one common exterior.
On successful local couplings the actual macroscopic disk tests
remain identical, even for paths going through other marked disks.
This is the quantitative second H_δ conditioning replacement. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators symmDiff

namespace KiwiLean.R404.Triangular

def jointLocatedDiskArms {ι : Type*} (R a b : ℝ) (z : ι → PhysicalPlane) : Set Config :=
  ⋂ i, locatedDiskArm R (z i) a b

def localSharedDiskCircuit (D : Set Site) (R δ : ℝ) (c : Site) (z : PhysicalPlane) :
    Set ((D → Bool) × (D → Bool)) :=
  {q | ∃ C : LatticeCycle, C.Surrounds c ∧ C.filled c ⊆ locatedDisk R z δ ∧
    (∀ x : D, x.val ∉ C.inside c → q.1 x = q.2 x) ∧
    C.vertices ⊆ localOpenSites D q.1 ∧ C.vertices ⊆ localOpenSites D q.2}

private theorem map_pair_restrict_of_power {R ν δ : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (hδ : 136*ν ≤ δ) {c : Site} {z : PhysicalPlane} (hc : c ∈ locatedDisk R z ν)
    {D : Set Site} (hD : locatedDisk R z δ ⊆ D) {w : Config × Config}
    (h : w ∈ insideOutSuccess c (insideOutSpatialCap R δ)) :
    (readColors D w.1, readColors D w.2) ∈ localSharedDiskCircuit D R δ c z := by
  obtain ⟨C,hSur,hSub,hAg,hL,hRim⟩ := insideOutSuccess_has_locatedDisk_common_circuit hR hν hδ hc h
  refine ⟨C,hSur,hSub,(fun x hx => hAg hx),?_,?_⟩
  · rw [localOpenSites_read]
    exact fun _ hx => ⟨hL hx,hD (hSub (Or.inr hx))⟩
  · rw [localOpenSites_read]
    exact fun _ hx => ⟨hRim hx,hD (hSub (Or.inr hx))⟩

private theorem diskProxy_congr_from_local_matches {ι : Type*} {D : ι → Set Site}
    {R δ K : ℝ} (c : ι → Site) (z : ι → PhysicalPlane) (o : ι)
    (hDis : Pairwise fun i j => δ+δ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + δ < K)
    {ω ω' : Config} (hExterior : Set.EqOn ω ω' (maskBlock D none))
    (hLocal : ∀ i, (readColors (D i) ω, readColors (D i) ω') ∈
      localSharedDiskCircuit (D i) R δ (c i) (z i)) :
    ω ∈ euclideanProxyEvent R δ K z o ↔ ω' ∈ euclideanProxyEvent R δ K z o := by
  have hh (i : ι) : ∃ C : LatticeCycle, C.Surrounds (c i) ∧ C.filled (c i) ⊆ locatedDisk R (z i) δ ∧
      (∀ x : D i, x.val ∉ C.inside (c i) → ω x.val = ω' x.val) ∧
      C.vertices ⊆ localOpenSites (D i) (readColors (D i) ω) ∧
      C.vertices ⊆ localOpenSites (D i) (readColors (D i) ω') := hLocal i
  choose C hCsur hCsub hCAgree hCOpen hCOpen' using hh
  let G : MultipointCircuits ι :=
    { center := c
      contour := C
      zone := fun i => locatedDisk R (z i) δ
      zone_disjoint := fun _ _ h => locatedDisk_disjoint (hDis h)
      inside_subset := fun i _ hx => hCsub i (Or.inl hx)
      rim_subset := fun i _ hx => hCsub i (Or.inr hx) }
  have ho : G.RimsOpen ω := by
    intro i
    have H := hCOpen i
    rw [localOpenSites_read] at H
    exact H.trans inter_subset_left
  have ho' : G.RimsOpen ω' := by
    intro i
    have H := hCOpen' i
    rw [localOpenSites_read] at H
    exact H.trans inter_subset_left
  have he : Set.EqOn ω ω' G.visible := by
    intro x hx
    by_cases h : ∃ i, x ∈ D i
    · obtain ⟨i,hi⟩ := h
      exact hCAgree i ⟨x,hi⟩ (hx i)
    · exact hExterior (show x ∈ maskBlock D none from fun i hi => h ⟨i,hi⟩)
  exact G.euclideanDiskProxy_congr_of_common_rims ho ho' he z o (fun _ => Subset.rfl) hDis hFar

private theorem some_local_preimage {D : Set Site} {E : Set Config} (hf : D.Finite)
    (h : ReadsColors D E) : ∃ T : Set (D → Bool), MeasurableSet T ∧ E = readColors D ⁻¹' T := by
  let _ : Finite D := hf.to_subtype
  exact ⟨_,(Set.to_countable _).measurableSet,readsColors_eq_fill_preimage h⟩

/-- The literal §3 second comparison, for any finite number of
marked points. The ambient configuration has the correct joint
conditional law on each side. The error is a finite sum of
single-mark failures; all successful common contours serve all
macroscopic tests simultaneously. -/
theorem conditional_proxy_compare_point_disk_arms_power {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R ν δ b Kcut : ℝ} (hR : 0 < R) (hν : 0 < ν) (hRν : 1 ≤ R*ν)
    (hδ : 136*ν ≤ δ) (hB : δ < b) (c : ι → Site) (z : ι → PhysicalPlane) (o : ι)
    (hc : ∀ i, c i ∈ locatedDisk R (z i) ν)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + δ < Kcut)
    {q K : ℝ≥0} (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ K)
    (hPos : ∀ i, siteLaw p (locatedPointArm R (c i) (z i) b) ≠ 0)
    (hRSW : ∀ (i : ι) (t : ℕ), 20 ≤ t → t ≤ insideOutSpatialCap R δ →
      (q : ℝ≥0∞) ≤ siteLaw p (openSurroundingCircuit (c i) t))
    (hRatio : ∀ (i : ι) (k : ℕ), k < insideOutBlockCount ν δ →
      siteLaw p {ω | OpenBetween ω (boxAround (c i) (8*insideOutHistoryScale R ν k+2))
        (locatedExterior R (z i) b)} ≤
        (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R (z i) ((insideOutHistoryScale R ν k : ℝ)/(4*R)) b)) :
    |((siteLaw p)[|jointLocatedPointArms R c z b]).real (euclideanProxyEvent R δ Kcut z o) -
      ((siteLaw p)[|jointLocatedDiskArms R ν b z]).real (euclideanProxyEvent R δ Kcut z o)| ≤
      (Fintype.card ι : ℝ) * ((1-insideOutGain q q K)⁻¹ * (136*ν/δ)^insideOutErrorExponent q K) := by
  let D (i : ι) := locatedDisk R (z i) (b+R⁻¹)
  let A (i : ι) := locatedPointArm R (c i) (z i) b
  let B (i : ι) := locatedDiskArm R (z i) ν b
  let P := euclideanProxyEvent R δ Kcut z o
  let err := (1-insideOutGain q q K)⁻¹ * (136*ν/δ)^insideOutErrorExponent q K
  have hνb : ν < b := by linarith only [hδ,hν,hB]
  have hD₁ : Pairwise (Disjoint on D) := fun _ _ hij => locatedDisk_disjoint (hDis hij)
  have hDfin (i : ι) : (D i).Finite := finite_locatedDisk hR (z i) _
  have hDskip (i : ι) : locatedDisk R (z i) δ ⊆ D i :=
    fun x hx => (show dist (scaledEquilateral R x) (z i) ≤ δ from hx).trans
      (hB.le.trans (le_add_of_nonneg_right (inv_nonneg.mpr hR.le)))
  have hA (i : ι) : ReadsColors (D i) (A i) := readsColors_locatedPointArm hR
    ((show dist (scaledEquilateral R (c i)) (z i) ≤ ν from hc i).trans_lt hνb)
  have hBLoc (i : ι) : ReadsColors (D i) (B i) := readsColors_locatedDiskArm hR (z i) hνb
  choose E hE hEqE using (fun i => some_local_preimage (hDfin i) (hA i))
  choose G hG hEqG using (fun i => some_local_preimage (hDfin i) (hBLoc i))
  choose γ hγ hγ₁ hγ₂ hFail using (fun i => insideOut_point_disk_coupling_power p hR hν hRν hδ hB
    (c i) (z i) (hc i) hq hq₁ hK (hPos i) (hRSW i) (hRatio i))
  let Ψ (i : ι) (w : Config × Config) := (readColors (D i) w.1,readColors (D i) w.2)
  let κ (i : ι) := Measure.map (Ψ i) (γ i)
  have hΨ (i : ι) : Measurable (Ψ i) :=
    ((measurePreserving_readColors (D i) p).measurable.comp measurable_fst).prodMk
      ((measurePreserving_readColors (D i) p).measurable.comp measurable_snd)
  let _ (i : ι) : IsProbabilityMeasure (γ i) := hγ i
  let _ (i : ι) : IsProbabilityMeasure (κ i) :=
    (Measure.isProbabilityMeasure_map_iff (hΨ i).aemeasurable).mpr (hγ i)
  have hκ₁ (i : ι) : MeasurePreserving Prod.fst (κ i) ((colorsOnLaw (D i) p)[|E i]) := by
    refine ⟨measurable_fst,?_⟩
    change ((γ i).map (Ψ i)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hΨ i)]
    change (γ i).map (readColors (D i) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurePreserving_readColors (D i) p).measurable measurable_fst,(hγ₁ i).map_eq]
    change Measure.map (readColors (D i)) ((siteLaw p)[|A i]) = _
    rw [hEqE i]
    exact (measurePreserving_cond_preimage (measurePreserving_readColors (D i) p) (hE i)).map_eq
  have hκ₂ (i : ι) : MeasurePreserving Prod.snd (κ i) ((colorsOnLaw (D i) p)[|G i]) := by
    refine ⟨measurable_snd,?_⟩
    change ((γ i).map (Ψ i)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hΨ i)]
    change (γ i).map (readColors (D i) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurePreserving_readColors (D i) p).measurable measurable_snd,(hγ₂ i).map_eq]
    change Measure.map (readColors (D i)) ((siteLaw p)[|B i]) = _
    rw [hEqG i]
    exact (measurePreserving_cond_preimage (measurePreserving_readColors (D i) p) (hG i)).map_eq
  let BadLocal (i : ι) := (localSharedDiskCircuit (D i) R δ (c i) (z i))ᶜ
  have hBadMe i : MeasurableSet (BadLocal i) := by
    let _ : Finite (D i) := (hDfin i).to_subtype
    exact (Set.to_countable _).measurableSet
  have hBad i : (κ i).real (BadLocal i) ≤ err := by
    have hSub : Ψ i ⁻¹' BadLocal i ⊆ (insideOutSuccess (c i) (insideOutSpatialCap R δ))ᶜ :=
      fun w hw he => hw (map_pair_restrict_of_power hR hν hδ (hc i) (hDskip i) he)
    rw [show κ i = Measure.map (Ψ i) (γ i) from rfl,map_measureReal_apply (hΨ i) (hBadMe i)]
    exact (measureReal_mono hSub).trans (hFail i)
  obtain ⟨Γ,hProb,hΓ₁,hΓ₂,hΓProj,hΓOut⟩ := exists_conditioned_block_coupling p D hD₁ E G hE hG κ hκ₁ hκ₂
  have hCond₁ : (⋂ i, readColors (D i) ⁻¹' E i) = jointLocatedPointArms R c z b := by
    unfold jointLocatedPointArms
    simp_rw [← hEqE]
    rfl
  have hCond₂ : (⋂ i, readColors (D i) ⁻¹' G i) = jointLocatedDiskArms R ν b z := by
    unfold jointLocatedDiskArms
    simp_rw [← hEqG]
    rfl
  rw [hCond₁] at hΓ₁
  rw [hCond₂] at hΓ₂
  have hMP : MeasurableSet P := measurableSet_diskCutoffProxy _ _ _
  let Mismatch := (Prod.fst ⁻¹' P) ∆ (Prod.snd ⁻¹' P)
  have hAbs :
      |((siteLaw p)[|jointLocatedPointArms R c z b]).real P -
        ((siteLaw p)[|jointLocatedDiskArms R ν b z]).real P| ≤ Γ.real Mismatch := by
    rw [← hΓ₁.map_eq,← hΓ₂.map_eq,map_measureReal_apply measurable_fst hMP,
      map_measureReal_apply measurable_snd hMP]
    exact abs_measureReal_sub_le_measureReal_symmDiff (hMP.preimage measurable_fst).nullMeasurableSet
      (hMP.preimage measurable_snd).nullMeasurableSet
  have hAE : Mismatch ≤ᵐ[Γ] ⋃ i, Ψ i ⁻¹' BadLocal i := by
    filter_upwards [hΓOut] with w he hm
    by_contra hn
    have hGood i : Ψ i w ∈ localSharedDiskCircuit (D i) R δ (c i) (z i) := by
      by_contra hb
      exact hn (mem_iUnion.mpr ⟨i,hb⟩)
    have hDis' : Pairwise fun i j => δ+δ < dist (z i) (z j) :=
      fun _ _ hij => (show δ+δ ≤ (b+R⁻¹)+(b+R⁻¹) by linarith [inv_nonneg.mpr hR.le]).trans_lt (hDis hij)
    have hh := diskProxy_congr_from_local_matches (D := D) c z o hDis' hFar he hGood
    exact (Set.mem_symmDiff.mp hm).elim (fun h => h.2 (hh.mp h.1)) (fun h => h.2 (hh.mpr h.1))
  have hΓbad i : Γ.real (Ψ i ⁻¹' BadLocal i) ≤ err := by
    rw [← map_measureReal_apply (hΨ i) (hBadMe i),(hΓProj i).map_eq]
    exact hBad i
  refine hAbs.trans ?_
  calc
    _ ≤ Γ.real (⋃ i, Ψ i ⁻¹' BadLocal i) :=
      ENNReal.toReal_mono (measure_ne_top Γ _) (measure_mono_ae hAE)
    _ ≤ ∑ i, Γ.real (Ψ i ⁻¹' BadLocal i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, err := Finset.sum_le_sum (fun i _ => hΓbad i)
    _ = _ := by simp [err]

#print axioms conditional_proxy_compare_point_disk_arms_power

end KiwiLean.R404.Triangular
