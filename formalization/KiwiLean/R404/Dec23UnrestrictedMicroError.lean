import KiwiLean.R404.Dec23UnrestrictedMicroGeometry
import KiwiLean.R404.TriangularMultipointCircuitError
/-! The quantitative first conditioning replacement relative to the
actual rare microscopic arms, with true plane connectivity including
infinite-cluster realizations. No outer radius or sealing is assumed. -/
noncomputable section
open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators symmDiff
namespace KiwiLean.R404.Triangular.PlaneFusion
private theorem multipoint_of_trials {ι : Type*} {R δ b b' : ℝ} 
    (x : ι → Site) (z : ι → PhysicalPlane) (o : ι)
    {t n : ℕ} (ht : 20 ≤ t) (hSmall : b' < b)
    (hCenters : ∀ i, x i ∈ locatedDisk R (z i) δ)
    (hFits : ∀ i, locatedDisk R (z i) δ ⊆ boxAround (x i) (t/4))
    (hBound : ∀ i, boxAround (x i) (annularTrialScale t n) ⊆ locatedDisk R (z i) b')
    (hDis : Pairwise fun i j => Disjoint (boxAround (x i) (annularTrialScale t n))
      (boxAround (x j) (annularTrialScale t n)))
    {ω : Config} (hArm : ω ∈ jointLocatedPointArms R x z b)
    (hGood : ∀ i, ω ∈ anyAnnularTrial (x i) t n) :
    (ω ∈ pointLinks x o) ↔ (ω ∈ radialLinks R δ z o) := by
  have hex (i : ι) : ∃ k : Fin n, ∃ C : AnnularCandidate (x i) (annularTrialScale t k.val),
      C.boundary ⊆ openSites ω := mem_iUnion.mp (hGood i)
  choose k C hC using hex
  have hk (i : ι) : annularTrialScale t (k i).val ≤ annularTrialScale t n :=
    annularTrialScale_mono t (k i).isLt.le
  let G : MultipointCircuits ι :=
    { center := x
      contour := fun i => (C i).val
      zone := fun i => boxAround (x i) (annularTrialScale t n)
      zone_disjoint := hDis
      inside_subset := fun i _ hh => (show latticeDist (x i) _ ≤ annularTrialScale t (k i).val from
        (C i).inside_subset_box hh).trans (hk i)
      rim_subset := fun i _ hh => (show latticeDist (x i) _ ≤ annularTrialScale t (k i).val from
        (C i).boundary_subset_box hh).trans (hk i) }
  have hInside (i : ι) : locatedDisk R (z i) δ ⊆ G.inside i := by
    have htk : t ≤ annularTrialScale t (k i).val := by
      simpa only [annularTrialScale,pow_zero,mul_one] using annularTrialScale_mono t (Nat.zero_le (k i).val)
    refine (hFits i).trans ?_
    intro y hy
    refine (C i).inner_box_inside (ht.trans htk) ?_
    exact (show latticeDist (x i) y ≤ t/4 from hy).trans (Nat.div_le_div_right htk)
  exact point_is_links_on_rims G hC z o hCenters hInside hBound hSmall (fun i=>mem_iInter.mp hArm i)

/-- Literal Eq. (6) pre-comparison, with n geometric RSW trials per
marked disk. The right side is relative to the simultaneous arm
probability, not the unconditioned probability of annular failures. -/
theorem unrestricted_point_comparison {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R δ b b' : ℝ} (hR : 0 < R)
    (x : ι → Site) (z : ι → PhysicalPlane) (o : ι)
    {t n : ℕ} (ht : 20 ≤ t) (hSmall : b' < b) (hδ : δ < b)
    (hCenters : ∀ i, x i ∈ locatedDisk R (z i) δ)
    (hFits : ∀ i, locatedDisk R (z i) δ ⊆ boxAround (x i) (t/4))
    (hBound : ∀ i, boxAround (x i) (annularTrialScale t n) ⊆ locatedDisk R (z i) b')
    (hDis : Pairwise fun i j => Disjoint (boxAround (x i) (annularTrialScale t n))
      (boxAround (x j) (annularTrialScale t n)))
    {q : ℝ} (hq : q ≤ 1) (hRSW : ∀ (i : ι) (k : Fin n), q ≤
      (siteLaw p).real (openSurroundingCircuit (x i) (annularTrialScale t k.val))) :
    |(siteLaw p).real (pointLinks x o ∩ jointLocatedPointArms R x z b) -
      (siteLaw p).real (radialLinks R δ z o ∩ jointLocatedPointArms R x z b)| ≤
        (siteLaw p).real (jointLocatedPointArms R x z b) * (Fintype.card ι * (1-q)^n) := by
  let μ := siteLaw p
  let A := jointLocatedPointArms R x z b
  let H := pointLinks x o
  let P := radialLinks R δ z o
  let S := ⋃ i, locatedDisk R (z i) (b+R⁻¹)
  have hS : S.Finite := Set.finite_iUnion (fun i => finite_locatedDisk hR (z i) _)
  have hArmLoc (i : ι) :
      ReadsColors (locatedDisk R (z i) (b+R⁻¹)) (locatedPointArm R (x i) (z i) b) :=
    readsColors_locatedPointArm hR ((show dist (scaledEquilateral R (x i)) (z i) ≤ δ from hCenters i).trans_lt hδ)
  have hA : ReadsColors S A := ReadsColors.iInter_same_support
    (fun i => (hArmLoc i).mono (fun _ ht => mem_iUnion.mpr ⟨i,ht⟩))
  have hiA : IncreasingColors A := by
    intro ω ω' hw he
    exact mem_iInter.mpr fun i => locatedPointArm_increasing R (x i) (z i) b (mem_iInter.mp hw i) he
  have hH : MeasurableSet H := by
    change MeasurableSet {w|∀i,Walk (openSites w) (x o) (x i)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _=>measurableSet_walk (fun a=>(measurableSet_singleton true).preimage (measurable_pi_apply a)) _ _
  have hP : MeasurableSet P := by
    change MeasurableSet {w|∀i,OpenBetween w (locatedDisk R (z o) δ) (locatedDisk R (z i) δ)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _=>measurableSet_openBetween _ _
  have hAm := hA.measurableSet hS
  have hSub : (H ∩ A) ∆ (P ∩ A) ⊆ ⋃ i, A ∩ (anyAnnularTrial (x i) t n)ᶜ := by
    intro ω hw
    have hh := Set.mem_symmDiff.mp hw
    have hwA : ω ∈ A := hh.elim (fun hh => hh.1.2) (fun hh => hh.1.2)
    by_contra hb
    have hGood (i : ι) : ω ∈ anyAnnularTrial (x i) t n := by
      by_contra hbad
      exact hb (mem_iUnion.mpr ⟨i,hwA,hbad⟩)
    have hEq : ω ∈ H ↔ ω ∈ P :=
      multipoint_of_trials x z o ht hSmall hCenters hFits hBound hDis hwA hGood
    exact hh.elim (fun hh => hh.2 ⟨hEq.mp hh.1.1,hwA⟩) (fun hh => hh.2 ⟨hEq.mpr hh.1.1,hwA⟩)
  calc
    _ ≤ μ.real ((H ∩ A) ∆ (P ∩ A)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hH.inter hAm).nullMeasurableSet
        (hP.inter hAm).nullMeasurableSet
    _ ≤ μ.real (⋃ i, A ∩ (anyAnnularTrial (x i) t n)ᶜ) := measureReal_mono hSub
    _ ≤ ∑ i, μ.real (A ∩ (anyAnnularTrial (x i) t n)ᶜ) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, μ.real A * (1-q)^n :=
      Finset.sum_le_sum (fun i _ => measureReal_condition_inter_noAnnularTrial_le p (x i) hS hA hiA
        (by omega) hq (hRSW i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

#print axioms unrestricted_point_comparison
end KiwiLean.R404.Triangular.PlaneFusion
